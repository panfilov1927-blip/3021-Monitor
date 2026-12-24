"""
3021 Монитор version 1.0
-------------------------------------------------
Выполняет:
- подключение к приборам серии 3021 через USB-RS485;
- запись адреса, скорости и протокола обмена;
- чтение и изменение уставок и коэффициентов;
- вывод показаний по протоколу Modbus RTU;
- запись лога обмена с прибором в файл;
- вывод журнала событий.

Требуется:
pip install pyserial
-------------------------------------------------
"""

import os
import sys
import time
import math
import queue
import struct
import threading
import tkinter as tk
from tkinter import ttk

try:
    import serial
    from serial.tools import list_ports
except ImportError:
    serial = None
    list_ports = None


# -----------------------------------------------------------------------------
# Конфигурация моделей и регистров
# -----------------------------------------------------------------------------

BAUD_TO_CODE = {
    1200: 4, 2400: 5, 4800: 6, 9600: 7,
    19200: 8, 38400: 9, 57600: 10, 115200: 11,
}

# TypeDev: старший байт — код модели, младший — версия.
TYPE_CODES = {
    0x41: "CA3021",
    0x42: "CB3021",
    0x61: "CA3021-3",
    0x62: "CB3021-3",
    0x43: "CC3021",
    0x4B: "CK3021",
    0x50: "CP3021",
    0x54: "CT3021",
}

# Диапазон адреса прибора.
ADDRESS_MIN, ADDRESS_MAX = 1, 255

# Отображаемые имена коэффициентов (внутри программы остаются Kt / Kn).
DISPLAY_NAMES = {"Kt": "Кт", "Kn": "Кн"}

# Строки обмена RX/TX и ошибки опроса на экране не показываются (в окне журнала только события);
# при включённой галочке «Записать лог» в файл пишется всё.
TRACE_PREFIXES = ("FT1.2 TX:", "FT1.2 RX:", "Modbus TX:", "Modbus RX:", "Ошибка опроса",
                   "FT1.2: нет ответа от прибора.", "Modbus: нет ответа от прибора.")

# Максимум строк в журнале; старые удаляются сверху.
LOG_MAX_LINES = 2000

# Минимальная высота окна.
# Если поставите меньше, например 480: окно сожмётся и растянется по содержимому.
MIN_WINDOW_HEIGHT = 606

# Уставки, которым разрешён знак минус. Остальные поля — только цифры.
SIGNED_SETTINGS = {"P min", "P max", "Q min", "Q max"}

# Коэффициенты, для которых значение 0 недопустимо.
NONZERO_SETTINGS = {"Kt", "Kn"}

# Коэффициенты вводятся с дробной частью (до 2 знаков, разделитель «.» или «,»).
DECIMAL_SETTINGS = {"Kt", "Kn", "F min", "F max"}
SETTING_DECIMALS = 2

# Мощность выводится с приставками (кило, мега), без экспоненты.
POWER_UNITS = {"Вт", "вар"}
POWER_SETPOINT_UNITS = {
    "I min": "А", "I max": "А", "U min": "В", "U max": "В",
    "P min": "Вт", "P max": "Вт", "Q min": "вар", "Q max": "вар",
    "F min": "Гц", "F max": "Гц",
}

# Допустимые диапазоны уставок для CC3021.
SETTING_LIMITS = {"F min": (40.0, 4999.5), "F max": (40.5, 5000.0)}

# Максимум цифр в поле: 8 (до 99 999 999).
SETTING_MAX_DIGITS = 8

# Таймауты обмена.
RESPONSE_WAIT = 0.065
USER_DATA_WAIT = 0.5
FRAME_MARGIN = 0.02
BITS_PER_BYTE = 11
READ_SLICE = 0.01

# Сколько ошибок опроса прибора подряд считается потерей связи.
# Если опрос через 3 секунды, то 3 ошибки = 9 секунд без связи.
# Увеличиваете интервал опроса - уменьшайте лимит ошибок, чтобы не ждать слишком долго.
# Не распространяется на ошибки COM-порта, которые считаются потерей связи (мгновенная реакция).
POLL_ERROR_LIMIT = 3

# Интервал опроса Modbus по умолчанию, секунд.
# Меняется в окне «Измерения» (от POLL_PERIOD_MIN до POLL_PERIOD_MAX).
POLL_PERIOD = 3
POLL_PERIOD_MIN = 1
POLL_PERIOD_MAX = 60

def is_port_failure(exc):
    return isinstance(exc, OSError) and not isinstance(exc, TimeoutError)


def short_error(exc):
    text = str(exc)
    if not is_port_failure(exc):
        return text
    if serial is not None and isinstance(exc, serial.SerialTimeoutException):
        return "таймаут записи в порт."
    if isinstance(exc, PermissionError) or "PermissionError" in text:
        return "порт недоступен (адаптер отключён или занят)."
    if isinstance(exc, FileNotFoundError) or "FileNotFoundError" in text:
        return "порт не найден"
    return "ошибка порта: " + " ".join(text.split())[:60]


class SettingInputError(ValueError):
    """Неверный ввод пользователя: запись в журнал и всплывающее окно."""


def setpoint_partner(name):
    if name.endswith(" min"):
        return name[:-4] + " max"
    if name.endswith(" max"):
        return name[:-4] + " min"
    return None


def scale_power(value, unit):
    magnitude = abs(value)
    if magnitude >= 1e6:
        return f"{value / 1e6:.3f}", "М" + unit
    if magnitude >= 1e3:
        return f"{value / 1e3:.3f}", "к" + unit
    return f"{value:.1f}", unit


def setting_decimals(name):
    return SETTING_DECIMALS if name in DECIMAL_SETTINGS else 0


def format_number(value, decimals):
    text = f"{round(value, decimals) + 0.0:.{decimals}f}"
    if decimals:
        text = text.rstrip("0").rstrip(".")
    return text


def format_setting(name, value):
    if name in DECIMAL_SETTINGS:
        return format_number(value, SETTING_DECIMALS)
    unit = POWER_SETPOINT_UNITS.get(name)
    if unit is None:
        return f"{value:.10g}"
    text, shown_unit = scale_power(value, unit)
    return f"{text} {shown_unit}"


def sanitize_number_text(text, signed, decimals):
    negative = signed and text.startswith("-")
    integer, fraction, separator = "", "", ""
    for ch in text:
        if ch in "0123456789":
            if separator:
                fraction += ch
            else:
                integer += ch
        elif ch in ".,":
            if decimals == 0 or separator:
                break
            separator = ch
    return ("-" if negative else "") + integer[:SETTING_MAX_DIGITS] + separator + fraction[:decimals]


def decode_user_data(raw):
    text = bytes(raw).split(b"\x00")[0].decode("cp1251", errors="replace").strip()
    return ", ".join(part.strip() for part in text.split(","))


POWER_MEASUREMENTS_3W = [
    ("Ia", 14, "А"),
    ("Ic", 18, "А"),
    ("Uab", 20, "В"),
    ("Ucb", 24, "В"),
    ("P", 32, "Вт"),
    ("Q", 40, "вар"),
    ("K", 42, "Cos φ"),
]
POWER_COEFFICIENTS = [("Kt", 100), ("Kn", 102)]

MODEL_CONFIG = {
    "CA3021": {
        "measurements": [("I", 14, "А")],
        "coefficients": [("Kt", 100)],
        "setpoints": [("I min", 114), ("I max", 116)],
    },
    "CA3021-3": {
        "measurements": [("Ia", 14, "А"), ("Ic", 18, "А")],
        "coefficients": [("Kt", 100)],
        "setpoints": [("I min", 114), ("I max", 116)],
    },
    "CB3021": {
        "measurements": [("U", 20, "В")],
        "coefficients": [("Kn", 102)],
        "setpoints": [("U min", 118), ("U max", 120)],
    },
    "CB3021-3": {
        "measurements": [("Ua", 20, "В"), ("Ub", 22, "В"), ("Uc", 24, "В")],
        "coefficients": [("Kn", 102)],
        "setpoints": [("U min", 118), ("U max", 120)],
    },
    "CP3021": {
        "measurements": POWER_MEASUREMENTS_3W,
        "coefficients": POWER_COEFFICIENTS,
        "setpoints": [("P min", 122), ("P max", 124)],
    },
    "CT3021": {
        "measurements": POWER_MEASUREMENTS_3W,
        "coefficients": POWER_COEFFICIENTS,
        "setpoints": [("Q min", 126), ("Q max", 128)],
    },
    "CC3021": {
        "measurements": [("F", 12, "Гц")],
        "coefficients": [],
        "setpoints": [("F min", 110), ("F max", 112)],
    },
    "CK3021": {
        "measurements": POWER_MEASUREMENTS_3W,
        "coefficients": POWER_COEFFICIENTS,
        "setpoints": [("P min", 122), ("P max", 124), ("Q min", 126), ("Q max", 128)],
    },
}

FT_PARAM_REGISTER = {
    100: 71, 102: 72,
    114: 53, 116: 54, 118: 55, 120: 56,
    122: 57, 124: 58, 126: 59, 128: 60,
    110: 51, 112: 52,
}


def modbus_crc(data: bytes) -> int:
    crc = 0xFFFF
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ 0xA001 if crc & 1 else crc >> 1
    return crc & 0xFFFF


def add_modbus_crc(data: bytes) -> bytes:
    crc = modbus_crc(data)
    return data + bytes((crc & 0xFF, (crc >> 8) & 0xFF))


def decode_typedev(value: int):
    type_code = (value >> 8) & 0xFF
    version = value & 0xFF
    return TYPE_CODES.get(type_code), version


# -----------------------------------------------------------------------------
# Низкоуровневый последовательный порт
# -----------------------------------------------------------------------------

LOG_FILE_PREFIX = "3021-monitor"
LINK_REGISTER_NAMES = {1: "адреса", 2: "скорости", 3: "протокола (0 = FT1.2, 1 = Modbus)"}
# Идет в лог файл: Запись адреса, скорости и протокола.

def app_folder():
    # Папка программы: рядом со скриптом или с собранным exe.
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


class DailyLog:
    # Суточные файлы журнала 3021-monitor-ДД-ММ-ГГГГ.txt без ротации: в течение дня запись дописывается
    # в файл этих суток. Папка и файл создаются только при включённой галочке «Записать лог».
    SEPARATOR = "-" * 34

    def __init__(self):
        self.file = None
        self.day = None
        self.device_title = ""  # Данные прибора (пользовательская строка): заголовок записи.

    @staticmethod
    def _folders():
        # Папка logs рядом с программой, а если писать туда нельзя — %LOCALAPPDATA%\3021Monitor\logs.
        return (os.path.join(app_folder(), "logs"),
                os.path.join(os.environ.get("LOCALAPPDATA", app_folder()), "3021Monitor", "logs"))

    def _ensure_open(self, ts):
        # Открывает файл суток, к которым относится момент ts. True — сутки сменились при открытом файле.
        day = time.strftime("%d-%m-%Y", time.localtime(ts))
        if self.file is not None and day == self.day:
            return False
        day_changed = self.file is not None
        self.close()
        error = OSError("Папка журнала недоступна.")
        for folder in self._folders():
            try:
                os.makedirs(folder, exist_ok=True)
                self.file = open(os.path.join(folder, f"{LOG_FILE_PREFIX}-{day}.txt"), "a", encoding="utf-8")
                break
            except OSError as exc:
                error = exc
        else:
            raise error
        self.day = day
        return day_changed

    def open_today(self):
        # Создаёт папку и файл текущих суток; возвращает путь к файлу.
        self._ensure_open(time.time())
        return self.file.name

    def _write_header_block(self):
        # Блок «для какого прибора идут записи»: разделитель, данные прибора, разделитель.
        self.file.write(f"{self.SEPARATOR}\n{self.device_title}\n{self.SEPARATOR}\n")
        self.file.flush()

    def write_header(self):
        self._ensure_open(time.time())
        self._write_header_block()

    def write(self, ts, message):
        if self._ensure_open(ts) and self.device_title:
            self._write_header_block()  # Новые сутки: в новом файле снова указываем прибор.
        stamp = time.strftime("%d.%m.%Y %H:%M:%S", time.localtime(ts))
        self.file.write(f"{stamp} {message}\n")
        self.file.flush()

    def close(self):
        if self.file is not None:
            try:
                self.file.close()
            except OSError:
                pass
        self.file = None
        self.day = None


def format_value(value):
    # Число для журнала без экспоненты: 400.0 -> "400", 410.911 -> "410.911", 1e7 -> "10000000".
    text = f"{value:.7g}"
    if "e" in text:
        text = f"{value:.0f}" if abs(value) >= 1 else f"{value:.8f}".rstrip("0").rstrip(".")
    return text


def describe_modbus_tx(frame):
    # Расшифровка запроса Modbus для журнала.
    try:
        func = frame[1]
        if func == 0x04:
            return f"[чтение рег. {int.from_bytes(frame[2:4], 'big')}]"
        if func == 0x10 and frame[6] == 4:
            value = struct.unpack("<f", bytes(frame[7:11]))[0]
            return f"[запись рег. {int.from_bytes(frame[2:4], 'big')} = {format_value(value)}]"
        if func == 0x14:
            return f"[чтение рег. {int.from_bytes(frame[6:8], 'big')}]"
        if func == 0x15:
            reg = frame[7]
            return f"[запись {LINK_REGISTER_NAMES.get(reg, f'рег. {reg}')} = {frame[10]}]"
    except (IndexError, struct.error):
        pass
    return ""


def describe_modbus_rx(request, response):
    # Расшифровка ответа Modbus.
    try:
        response = bytes(response)
        if len(response) < 5:
            return ""
        if add_modbus_crc(response[:-2]) != response:
            return "[ошибка CRC]"
        func = response[1]
        if func & 0x80:
            return f"[исключение Modbus: код {response[2]:02d}]"
        if func == 0x04:
            reg = int.from_bytes(request[2:4], "big")
            data = response[3:3 + response[2]]
            if len(data) == 4:
                return f"[рег. {reg} = {format_value(struct.unpack('<f', data)[0])}]"
            if len(data) == 2:
                raw = int.from_bytes(data, "big")
                if reg == 10:
                    model, version = decode_typedev(raw)
                    return f"[рег. {reg} = 0x{raw:04X} ({model or 'неизвестный тип'}, версия {version})]"
                return f"[рег. {reg} = 0x{raw:04X}]"
        if func == 0x14:
            reg = int.from_bytes(request[6:8], "big")
            return f"[рег. {reg} = {decode_user_data(response[5:5 + response[3]])}]"
        if func in (0x10, 0x15):
            return "[подтверждено]"
    except (IndexError, struct.error):
        pass
    return ""


def describe_ft_frame(direction, frame):
    # Расшифровка кадра FT1.2
    try:
        frame = bytes(frame)
        if frame[0] == 0x10:
            return "[ACK]" if direction == "RX" else ""
        if frame[0] != 0x68 or frame[6] != 0xA0:
            return ""
        cause = frame[8]
        reg = int.from_bytes(frame[10:12], "little")
        data = frame[12:-2]
        if direction == "TX":
            if cause == 0x2B:
                return f"[чтение рег. {reg}]"
            if cause == 0x2A and len(data) == 4:
                return f"[запись рег. {reg} = {format_value(struct.unpack('<f', data)[0])}]"
            if cause == 0x2A and len(data) == 1:
                return f"[запись рег. {reg} = {data[0]}]"
        else:
            if reg == 201:
                return f"[рег. {reg} = {decode_user_data(data)}]"
            if len(data) == 4:
                return f"[рег. {reg} = {format_value(struct.unpack('<f', data)[0])}]"
            if len(data) == 2:
                raw = int.from_bytes(data, "little")
                model, version = decode_typedev(raw)
                return f"[рег. {reg} = 0x{raw:04X} ({model or 'неизвестный тип'}, версия {version})]"
    except (IndexError, struct.error):
        pass
    return ""


class SerialTransport:
    def __init__(self):
        self.port = None
        self.lock = threading.RLock()
        self.logger = None
        self.baudrate = 9600
        self.session_id = 0
        self.stop_event = None

    def byte_time(self):
        return BITS_PER_BYTE / self.baudrate

    def response_wait(self, max_response_bytes=30):
        # Время обработки запроса прибором + передача ответа максимальной длины.
        return RESPONSE_WAIT + max_response_bytes * self.byte_time()

    def modbus_wait(self):
        # Время на обработку запроса прибором.
        # На низких скоростях прибор тратит на обработку команды
        # существенно больше времени (см. FT1.2: там ~30 байтовых
        # интервалов даёт запас, достаточный для 1200 бод).
        # Берём максимум из базового значения и 30 «байтовых» интервалов.
        return max(RESPONSE_WAIT + 5 * self.byte_time(), 30 * self.byte_time())

    def frame_margin(self):
        # Межбайтовая/межкадровая пауза, на низких скоростях растёт.
        return max(FRAME_MARGIN, 5 * self.byte_time())

    def open(self, port_name, baudrate, parity, stopbits, stop_event=None):
        if serial is None:
            raise RuntimeError("Не установлен pyserial. Выполните: pip install pyserial")
        with self.lock:
            # Прерываем предыдущую операцию, но не ту, для которой открываем порт
            # (попытки FT1.2 и Modbus идут на одном событии остановки).
            self.close(signal=self.stop_event is not stop_event)
            self.session_id += 1
            self.stop_event = stop_event
            self.baudrate = int(baudrate)
            self.port = serial.Serial(
                port=port_name,
                baudrate=int(baudrate),
                bytesize=serial.EIGHTBITS,
                parity=parity,
                stopbits=stopbits,
                timeout=READ_SLICE,
                write_timeout=0.5,
            )
            return self.session_id

    def close(self, signal=True):
        # signal=False: только закрыть порт, не прерывая текущую операцию (смена протокола при подключении).
        with self.lock:
            self.session_id += 1
            if signal and self.stop_event is not None:
                self.stop_event.set()
            if self.port is not None:
                try:
                    self.port.close()
                except Exception:
                    pass
                finally:
                    self.port = None

    def check_session(self, session_id):
        if session_id is not None and session_id != self.session_id:
            raise RuntimeError("Сессия COM-порта закрыта.")
        if self.stop_event is not None and self.stop_event.is_set():
            raise RuntimeError("Операция прервана.")

    def exchange(self, request: bytes, expected_min=5, wait=None, session_id=None):
        with self.lock:
            self.check_session(session_id)
            if self.port is None or not self.port.is_open:
                raise RuntimeError("COM-порт не открыт.")
            self.port.reset_input_buffer()
            if self.baudrate <= 4800:
                # 3.5 символа межкадровой паузы по Modbus RTU.
                time.sleep(3.5 * self.byte_time())
            if self.logger:
                note = describe_modbus_tx(request)
                self.logger(f"Modbus TX: {request.hex(' ').upper()}" + (f" {note}" if note else ""))
            self.port.write(request)
            self.port.flush()
            if wait is None:
                wait = self.modbus_wait()
            deadline = time.monotonic() + wait + expected_min * self.byte_time() + self.frame_margin()
            data = bytearray()
            while time.monotonic() < deadline:
                self.check_session(session_id)
                waiting = self.port.in_waiting
                chunk = self.port.read(waiting if waiting else 1)
                if chunk:
                    data.extend(chunk)
                    if len(data) >= expected_min:
                        time.sleep(0.015)
                        if self.port.in_waiting:
                            data.extend(self.port.read(self.port.in_waiting))
                        break
            if not data:
                raise TimeoutError("нет ответа от прибора.")
            if self.logger:
                note = describe_modbus_rx(request, data)
                self.logger(f"Modbus RX: {bytes(data).hex(' ').upper()}" + (f" {note}" if note else ""))
            return bytes(data)

    def send_only(self, request: bytes, session_id=None):
        # Отправка кадра без чтения ответа. Нужно при смене скорости:
        # прибор отвечает уже на новой скорости, получается мусор в логе.
        with self.lock:
            self.check_session(session_id)
            if self.port is None or not self.port.is_open:
                raise RuntimeError("COM-порт не открыт.")
            self.port.reset_input_buffer()
            if self.baudrate <= 4800:
                time.sleep(3.5 * self.byte_time())
            if self.logger:
                note = describe_modbus_tx(request)
                self.logger(f"Modbus TX: {request.hex(' ').upper()}" + (f" {note}" if note else ""))
            self.port.write(request)
            self.port.flush()
            # Ждём физического выхода кадра: старый драйвер CH340 при закрытии
            # порта сбрасывает буфер передачи и обрезает хвост кадра.
            time.sleep(len(request) * self.byte_time() + 0.02)

# -----------------------------------------------------------------------------
# Modbus RTU
# -----------------------------------------------------------------------------

class ModbusClient:
    def __init__(self, transport: SerialTransport, address: int, session_id: int):
        self.transport = transport
        self.address = int(address)
        self.session_id = session_id

    def _check(self, response, function):
        if len(response) < 5:
            raise ValueError(f"Короткий ответ Modbus: {response.hex(' ')}")
        if modbus_crc(response[:-2]) != int.from_bytes(response[-2:], "little"):
            raise ValueError(f"Ошибка CRC Modbus: {response.hex(' ')}")
        if response[0] != self.address:
            raise ValueError(f"Ответ от адреса {response[0]}, ожидался {self.address}")
        if response[1] == (function | 0x80):
            raise ValueError(f"Исключение Modbus: код {response[2]:02X}")
        if response[1] != function:
            raise ValueError(f"Неожиданная функция Modbus: {response[1]:02X}")
        return response

    def read_registers(self, start, count):
        request = add_modbus_crc(
            bytes((self.address, 0x04, (start >> 8) & 0xFF, start & 0xFF,
                   (count >> 8) & 0xFF, count & 0xFF))
        )
        response = self.transport.exchange(
            request, expected_min=5 + count * 2, session_id=self.session_id
        )
        self._check(response, 0x04)
        byte_count = response[2]
        if byte_count != count * 2 or len(response) < 5 + byte_count:
            raise ValueError("Неверная длина ответа Modbus.")
        return response[3:3 + byte_count]

    def read_float(self, register):
        raw = self.read_registers(register, 2)
        return struct.unpack("<f", raw)[0]

    def read_u16(self, register):
        raw = self.read_registers(register, 1)
        return int.from_bytes(raw, "big")

    def read_user_data(self):
        body = bytes((self.address, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC9, 0x00, 0x00))
        wait = USER_DATA_WAIT + 40 * self.transport.byte_time()
        response = self.transport.exchange(
            add_modbus_crc(body), expected_min=39, wait=wait, session_id=self.session_id
        )
        self._check(response, 0x14)
        count = response[3]
        if len(response) < 5 + count + 2:
            raise ValueError("Неверная длина ответа на чтение пользовательских данных.")
        return response[5:5 + count]

    def write_float(self, register, value):
        data = struct.pack("<f", float(value))
        body = bytes((
            self.address, 0x10,
            (register >> 8) & 0xFF, register & 0xFF,
            0x00, 0x02, 0x04,
        )) + data
        response = self.transport.exchange(
            add_modbus_crc(body), expected_min=8, session_id=self.session_id
        )
        self._check(response, 0x10)
        if response[2:6] != body[2:6]:
            raise ValueError("Подтверждение FC16 не совпадает с запросом.")

    # FC21 (запись адреса, скорости, протокола).
    def write_fc21_byte(self, register, value, expect_reply=True):
        payload = bytes((self.address, 0x15, 0x01, 0x00, 0x00, 0x00,
                         (register >> 8) & 0xFF, register & 0xFF,
                         0x00, 0x01, int(value) & 0xFF))
        request = add_modbus_crc(payload)
        if not expect_reply:
            # Смена скорости: ответ приходит на новой скорости — не читаем.
            self.transport.send_only(request, session_id=self.session_id)
            return
        response = self.transport.exchange(request, expected_min=13, session_id=self.session_id)
        self._check(response, 0x15)
        if response[:-2] != payload:
            raise ValueError("Ответ FC21 не совпадает с запросом.")


# -----------------------------------------------------------------------------
# FT1.2 — только идентификация и настройка
# -----------------------------------------------------------------------------

class FT12Client:
    def __init__(self, transport: SerialTransport, address: int, session_id: int, logger=None):
        self.transport = transport
        self.address = int(address)
        self.session_id = session_id
        self.fcb = 0
        self.logger = logger

    def _log_hex(self, direction, frame):
        if self.logger:
            note = describe_ft_frame(direction, frame)
            self.logger(f"FT1.2 {direction}: {bytes(frame).hex(' ').upper()}" + (f" {note}" if note else ""))

    @staticmethod
    def _variable_frame(control, address, user_data):
        length = 2 + len(user_data)
        body = bytes((control, address)) + user_data
        checksum = sum(body) & 0xFF
        return bytes((0x68, length, length, 0x68)) + body + bytes((checksum, 0x16))

    def _next_control(self):
        control = 0x53 if self.fcb == 0 else 0x73
        self.fcb ^= 1
        return control

    @staticmethod
    def _read_exact(port, count, deadline):
        result = bytearray()
        old_timeout = port.timeout
        try:
            while len(result) < count:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                port.timeout = min(remaining, 0.05)
                part = port.read(count - len(result))
                if part:
                    result.extend(part)
            return bytes(result)
        finally:
            port.timeout = old_timeout

    def _read_frame(self, wait=None):
        if wait is None:
            wait = self.transport.response_wait()
        port = self.transport.port
        if port is None or not port.is_open:
            raise RuntimeError("COM-порт не открыт.")
        byte_time = self.transport.byte_time()
        margin = self.transport.frame_margin()
        deadline = time.monotonic() + wait
        old_timeout = port.timeout
        try:
            while time.monotonic() < deadline:
                self.transport.check_session(self.session_id)
                remaining = deadline - time.monotonic()
                port.timeout = min(max(remaining, 0.001), 0.05)
                first = port.read(1)
                if not first or first[0] not in (0x10, 0x68):
                    continue
                try:
                    if first[0] == 0x10:
                        tail = self._read_exact(port, 4, time.monotonic() + 4 * byte_time + margin)
                        if len(tail) != 4:
                            raise TimeoutError("Таймаут при чтении фиксированного кадра FT1.2.")
                        frame = first + tail
                        if frame[-1] != 0x16:
                            raise ValueError(f"Неверный конец фиксированного кадра FT1.2: {frame.hex(' ').upper()}")
                        if ((frame[1] + frame[2]) & 0xFF) != frame[3]:
                            raise ValueError(f"Ошибка контрольной суммы фиксированного кадра FT1.2: {frame.hex(' ').upper()}")
                    else:
                        header_tail = self._read_exact(port, 5, time.monotonic() + 5 * byte_time + margin)
                        if len(header_tail) != 5:
                            raise TimeoutError("Таймаут при чтении заголовка переменного кадра FT1.2.")
                        header = first + header_tail
                        length = header[1]
                        if header[2] != length or header[3] != 0x68:
                            raise ValueError(f"Неверный заголовок переменного кадра FT1.2: {header.hex(' ').upper()}")
                        if length < 2 or length > 249:
                            raise ValueError(f"Недопустимая длина кадра FT1.2: {length}.")
                        remaining_count = (length + 6) - len(header)
                        tail = self._read_exact(port, remaining_count, time.monotonic() + remaining_count * byte_time + margin)
                        if len(tail) != remaining_count:
                            raise TimeoutError(
                                f"Таймаут при чтении тела FT1.2: получено {len(header) + len(tail)} "
                                f"из {length + 6} байт."
                            )
                        frame = header + tail
                        if frame[-1] != 0x16:
                            raise ValueError(f"Неверный конец переменного кадра FT1.2: {frame.hex(' ').upper()}")
                        if (sum(frame[4:-2]) & 0xFF) != frame[-2]:
                            raise ValueError(f"Ошибка контрольной суммы переменного кадра FT1.2: {frame.hex(' ').upper()}")
                    self._log_hex("RX", frame)
                    return frame
                except (ValueError, TimeoutError) as exc:
                    if self.logger:
                        self.logger(f"FT1.2: кадр отброшен — {exc} Поиск следующего стартового байта.")
                    continue
            raise TimeoutError("нет ответа от прибора.")
        finally:
            port.timeout = old_timeout

    def exchange(self, request, wait=None):
        with self.transport.lock:
            self.transport.check_session(self.session_id)
            port = self.transport.port
            if port is None or not port.is_open:
                raise RuntimeError("COM-порт не открыт.")
            port.reset_input_buffer()
            # 3.5 символа межкадровой паузы FT1.2 — важно на 1200/2400/4800 бод,
            # чтобы прибор успел закрыть предыдущий кадр и детектировать новый.
            if self.transport.baudrate <= 4800:
                time.sleep(3.5 * self.transport.byte_time())
            self._log_hex("TX", request)
            port.write(request)
            port.flush()
            return self._read_frame(wait)

    def _read_register_bytes(self, register, control=None, wait=None):
        user = bytes((0xA0, 0x01, 0x2B, self.address,
                      register & 0xFF, (register >> 8) & 0xFF))
        if control is None:
            control = self._next_control()
        request = self._variable_frame(control, self.address, user)
        response = self.exchange(request, wait)
        if len(response) < 14 or response[0] != 0x68:
            raise ValueError(f"Некорректный ответ FT1.2: {response.hex(' ')}")
        if response[4] != 0x08 or response[5] != self.address:
            raise ValueError(f"Неожиданный ответ FT1.2: {response.hex(' ')}")
        if response[6] != 0xA0 or response[8] != 0x2B:
            raise ValueError(f"Ответ не содержит ASDU 160/чтение: {response.hex(' ')}")
        ioa = response[10] | (response[11] << 8)
        if ioa != register:
            raise ValueError("В ответе FT1.2 указан другой регистр.")
        return response[12:-2]

    def read_parameter(self, register):
        data = self._read_register_bytes(register, control=0x43)
        if len(data) < 2:
            raise ValueError("В ответе FT1.2 нет значения регистра.")
        self.fcb = 1
        return int.from_bytes(data[:2], "little")

    def read_float_parameter(self, register):
        data = self._read_register_bytes(register)
        if len(data) < 4:
            raise ValueError("В ответе FT1.2 нет значения float.")
        return struct.unpack("<f", data[:4])[0]

    def read_user_data(self):
        return self._read_register_bytes(201, wait=self.transport.response_wait(40))

    def write_parameter(self, register, value):
        user = bytes((0xA0, 0x01, 0x2A, self.address,
                      register & 0xFF, (register >> 8) & 0xFF,
                      int(value) & 0xFF))
        request = self._variable_frame(self._next_control(), self.address, user)
        if register in (152, 153):
            with self.transport.lock:
                self.transport.check_session(self.session_id)
                port = self.transport.port
                if port is None or not port.is_open:
                    raise RuntimeError("COM-порт не открыт.")
                port.reset_input_buffer()
                if self.transport.baudrate <= 4800:
                    time.sleep(3.5 * self.transport.byte_time())
                self._log_hex("TX", request)
                port.write(request)
                port.flush()
                # 153: ответ не предусмотрен протоколом.
                # 152: прибор переключает скорость сразу, ACK на старой скорости не приходит.
                # Ждём выдачу всех байтов, чтобы при закрытии порта не обрезался хвост кадра.
                time.sleep(len(request) * self.transport.byte_time() + 0.02)
            return
        response = self.exchange(request)
        expected_addrs = {self.address}
        if register == 151:
            expected_addrs.add(int(value) & 0xFF)
        if response[0] != 0x10 or response[1] != 0x00 or response[2] not in expected_addrs:
            raise ValueError(f"Нет корректного ответа на запись FT1.2: {response.hex(' ')}")

    def write_float_parameter(self, register, value):
        data = struct.pack("<f", float(value))
        user = bytes((0xA0, 0x01, 0x2A, self.address,
                      register & 0xFF, (register >> 8) & 0xFF)) + data
        request = self._variable_frame(self._next_control(), self.address, user)
        response = self.exchange(request)
        if response[0] != 0x10 or response[1] != 0x00 or response[2] != self.address:
            raise ValueError(f"Нет корректного ответа на запись FT1.2: {response.hex(' ')}")


def resource_path(name):
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base, name)


# -----------------------------------------------------------------------------
# GUI + единый фоновый воркер
# -----------------------------------------------------------------------------

class MonitorApp:
    def __init__(self, root):
        self.root = root
        try:
            self.root.iconbitmap(default=resource_path("3021.ico"))
        except tk.TclError:
            pass
        self.root.title("3021 Монитор - не подключен.")

        self.transport = SerialTransport()
        self.transport.logger = self._log_any_thread

        self.protocol_mode = None
        self.model = None
        self.version = None
        self.address = 1
        self.baudrate = 9600
        self.session_id = 0
        self.conn_gen = 0
        self.busy = False
        self._loading_params = False

        self.ui_queue = queue.Queue()
        self.cmd_queue = queue.Queue()
        self.daily_log = DailyLog()
        self.recording = False  # Идёт запись лога в файл (галочка «Записать лог»).
        self.poll_period = float(POLL_PERIOD)  # Текущий интервал опроса; фоновый поток читает это число.
        self.log_queue = queue.Queue()

        self.worker_stop = threading.Event()
        self.scan_stop = threading.Event()
        self.poll_stop = threading.Event()

        self._build_ui()
        self._fit_window(center=True)
        self.refresh_ports()

        self.worker_thread = threading.Thread(target=self._io_worker, daemon=True)
        self.worker_thread.start()

        self.root.after(50, self._process_queue)
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)

    def _build_ui(self):
        top = ttk.LabelFrame(self.root, text="Подключение")
        top.pack(fill="x", padx=10, pady=8)

        ttk.Label(top, text="COM-порт:").grid(row=0, column=0, padx=5, pady=6)
        self.port_var = tk.StringVar()
        self.port_combo = ttk.Combobox(top, textvariable=self.port_var, width=10, state="readonly")
        self.port_combo.grid(row=0, column=1, padx=5)
        ttk.Button(top, text="Обновить COM", command=self.refresh_ports).grid(row=0, column=2, padx=4)

        ttk.Label(top, text="Адрес:").grid(row=0, column=3, padx=5)
        self.address_var = tk.StringVar(value="1")
        self._make_address_entry(top, self.address_var, width=6).grid(row=0, column=4, padx=4)
        self.scanning = False
        self.scan_found_address = None
        self.scan_restore = ADDRESS_MIN
        self.scan_btn = ttk.Button(top, text="Скан", width=6, command=self.toggle_scan)
        self.scan_btn.grid(row=0, column=5, padx=4)

        self.baud_var = tk.StringVar(value="9600")
        self.baud_label = ttk.Label(top, text="Скорость:")
        self.baud_combo = ttk.Combobox(
            top, textvariable=self.baud_var, width=10, state="readonly",
            values=[str(x) for x in BAUD_TO_CODE]
        )
        self.connect_btn = ttk.Button(top, text="Подключить", command=self.start_connect)
        self.disconnect_btn = ttk.Button(top, text="Отключить", command=self.on_disconnect_click)
        self._grid_top_tail(wrapped=False)

        self.user_text = ""
        self.status_var = tk.StringVar(value="Не подключен.")
        self.status_label = ttk.Label(
            self.root, textvariable=self.status_var, foreground="blue", anchor="w"
        )
        self.status_label.pack(fill="x", padx=14, pady=(0, 5))

        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill="both", expand=True, padx=10, pady=5)

        self.measure_tab = ttk.Frame(self.notebook)
        self.settings_tab = ttk.Frame(self.notebook)
        self.notebook.add(self.measure_tab, text="Измерения")
        self.notebook.add(self.settings_tab, text="Настройки")
        self.notebook.bind("<<NotebookTabChanged>>", lambda _e: self.root.after_idle(self._drop_entry_focus))

        # Интервал опроса: поле ввода под таблицей показаний (не изменяется при смене модели).
        poll_row = ttk.Frame(self.measure_tab)
        poll_row.pack(side="bottom", fill="x", padx=8, pady=(0, 6))
        ttk.Label(poll_row, text="Интервал опроса, секунды:").pack(side="left")
        self.poll_period_var = tk.StringVar(value=str(POLL_PERIOD))
        digits_only = (self.root.register(lambda value: value == "" or (value.isdigit() and len(value) <= 2)), "%P")
        poll_spin = ttk.Spinbox(poll_row, from_=POLL_PERIOD_MIN, to=POLL_PERIOD_MAX, width=4,
                                textvariable=self.poll_period_var, validate="key", validatecommand=digits_only,
                                command=self._apply_poll_period)
        poll_spin.pack(side="left", padx=6)
        poll_spin.bind("<Return>", lambda _e: self._apply_poll_period())
        poll_spin.bind("<FocusOut>", lambda _e: self._apply_poll_period())

        self.measure_frame = ttk.LabelFrame(self.measure_tab, text="Показания")
        self.measure_frame.pack(fill="both", expand=True, padx=8, pady=6)
        self.measure_headers = ("Параметр:", "Значение:", "Единицы измерения:")
        for col, header in enumerate(self.measure_headers):
            ttk.Label(self.measure_frame, text=header, font=("Segoe UI", 10, "bold")).grid(
                row=0, column=col, padx=12, pady=8, sticky="w"
            )
        self.measure_rows = {}

        self.settings_frame = ttk.Frame(self.settings_tab)
        self.settings_frame.pack(fill="both", expand=True, padx=8, pady=8)

        self.comm_frame = ttk.LabelFrame(
            self.settings_frame, text="Параметры связи", padding=(0, 0, 0, 8))
        self.comm_frame.pack(fill="x", pady=5)
        self._build_comm_settings()

        self.coefficients_frame = ttk.LabelFrame(
            self.settings_frame, text="Коэффициенты", padding=(0, 0, 0, 8)
        )
        self.coefficients_frame.pack(fill="x", pady=5)
        ttk.Frame(self.coefficients_frame, height=10).pack(side="bottom", fill="x")

        self.setpoints_frame = ttk.LabelFrame(
            self.settings_frame, text="Уставки", padding=(0, 0, 0, 8)
        )
        self.setpoints_frame.pack(fill="x", pady=5)
        ttk.Frame(self.setpoints_frame, height=10).pack(side="bottom", fill="x")

        self.coefficient_entries = {}
        self.setpoint_entries = {}
        self.setpoint_values = {}
        self.setting_last_valid = {}

        log_frame = ttk.LabelFrame(self.root, text="Журнал")
        log_frame.pack(fill="both", expand=False, padx=10, pady=6)
        self.save_log_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(log_frame, text="Записать лог", variable=self.save_log_var,
                        command=self._on_save_log_toggle).pack(anchor="w", padx=5, pady=(3, 0))
        text_frame = ttk.Frame(log_frame)
        text_frame.pack(fill="both", expand=True, padx=5, pady=5)
        self.log_text = tk.Text(text_frame, height=7, wrap="word", state="disabled")
        scroll = ttk.Scrollbar(text_frame, orient="vertical", command=self.log_text.yview)
        self.log_text.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.log_text.pack(side="left", fill="both", expand=True)

    def _grid_top_tail(self, wrapped):
        if wrapped:
            self.baud_label.grid(row=1, column=0, padx=5, pady=(0, 6), sticky="e")
            self.baud_combo.grid(row=1, column=1, padx=5, pady=(0, 6), sticky="w")
            self.connect_btn.grid(row=1, column=2, padx=4, pady=(0, 6))
            self.disconnect_btn.grid(row=1, column=3, columnspan=2, padx=4, pady=(0, 6), sticky="w")
        else:
            self.baud_label.grid(row=0, column=6, padx=5, pady=0, sticky="")
            self.baud_combo.grid(row=0, column=7, padx=4, pady=0, sticky="")
            self.connect_btn.grid(row=0, column=8, padx=8, pady=0)
            self.disconnect_btn.grid(row=0, column=9, padx=4, pady=0, columnspan=1, sticky="")
        self.top_wrapped = wrapped

    def _fit_window(self, center=False):
        self.root.update_idletasks()
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        limit_w = screen_w - 40
        if self.root.winfo_reqwidth() > limit_w and not self.top_wrapped:
            self._grid_top_tail(wrapped=True)
            self.root.update_idletasks()
        req_w = self.root.winfo_reqwidth()
        width = min(max(req_w, self.root.winfo_width()), limit_w)
        height = min(max(self.root.winfo_reqheight(), self.root.winfo_height(), MIN_WINDOW_HEIGHT), screen_h - 80)

        if center:
            # Центрируем только при старте программы.
            x = (screen_w - width) // 2
            y = (screen_h - height) // 2
            self.root.geometry(f"{width}x{height}+{x}+{y}")
        else:
            # При перестройке интерфейса меняем только размер, позицию не трогаем.
            self.root.geometry(f"{width}x{height}")

        self.root.minsize(min(req_w, limit_w), 300)

    def _center_window(self, win):
        if self.root.state() == "iconic":
            self.root.deiconify()
        win.withdraw()
        self.root.update_idletasks()
        win.update_idletasks()
        root_x, root_y = self.root.winfo_rootx(), self.root.winfo_rooty()
        root_w, root_h = self.root.winfo_width(), self.root.winfo_height()
        win_w, win_h = win.winfo_reqwidth(), win.winfo_reqheight()
        x = root_x + (root_w - win_w) // 2
        y = root_y + (root_h - win_h) // 2
        win.geometry(f"+{x}+{y}")
        win.deiconify()
        win.wait_visibility()

    def _msg_box(self, kind, title, message):
        win = tk.Toplevel(self.root)
        win.title(title)
        win.transient(self.root)
        win.resizable(False, False)
        result = {"value": False if kind == "askyesno" else None}

        frame = ttk.Frame(win, padding=16)
        frame.pack(fill="both", expand=True)

        badge_map = {
            "error": ("✖", "#b00020"),
            "warning": ("⚠", "#b26a00"),
            "info": ("ℹ", "#1565c0"),
            "askyesno": ("?", "#1565c0"),
        }
        glyph, color = badge_map.get(kind, ("ℹ", "#1565c0"))
        top_row = ttk.Frame(frame)
        top_row.pack(fill="x")
        tk.Label(top_row, text=glyph, font=("Segoe UI", 16, "bold"), fg=color).pack(side="left", padx=(0, 12))
        ttk.Label(top_row, text=message, wraplength=420, justify="left").pack(side="left", fill="x", expand=True)

        btns = ttk.Frame(frame)
        btns.pack(fill="x", pady=(16, 0))

        def finish(val):
            result["value"] = val
            win.destroy()

        if kind == "askyesno":
            ttk.Button(btns, text="Нет", width=10, command=lambda: finish(False)).pack(side="right", padx=(6, 0))
            yes_btn = ttk.Button(btns, text="Да", width=10, command=lambda: finish(True))
            yes_btn.pack(side="right")
            yes_btn.focus_set()
        else:
            ok_btn = ttk.Button(btns, text="ОК", width=10, command=lambda: finish(True))
            ok_btn.pack(side="right")
            ok_btn.focus_set()

        win.protocol("WM_DELETE_WINDOW", lambda: finish(False if kind == "askyesno" else None))
        win.bind("<Escape>", lambda _e: finish(False if kind == "askyesno" else None))
        self._center_window(win)
        win.grab_set()
        self.root.wait_window(win)
        return result["value"]

    def _drop_entry_focus(self):
        self.notebook.focus_set()
        self.new_address_entry.selection_clear()

    def _build_comm_settings(self):
        self.new_address_var = tk.StringVar(value="1")
        self.new_baud_var = tk.StringVar(value="9600")
        self.new_protocol_var = tk.StringVar(value="Modbus RTU")

        ttk.Label(self.comm_frame, text="Новый адрес").grid(row=0, column=0, padx=6, pady=5, sticky="w")
        self.new_address_entry = self._make_address_entry(self.comm_frame, self.new_address_var, width=6)
        self.new_address_entry.grid(row=0, column=1, sticky="w")
        ttk.Button(self.comm_frame, text="Записать адрес", width=18,
                   command=lambda: self.write_link_setting("address")).grid(row=0, column=2, padx=(12, 5))

        baud_box = ttk.Frame(self.comm_frame)
        baud_box.grid(row=0, column=3, columnspan=3, padx=(14, 0), sticky="w")
        ttk.Label(baud_box, text="Новая скорость").pack(side="left", padx=(0, 19))
        self.new_baud_combo = ttk.Combobox(
            baud_box, textvariable=self.new_baud_var, width=10, state="readonly",
            values=[str(x) for x in BAUD_TO_CODE]
        )
        self.new_baud_combo.pack(side="left")
        ttk.Button(baud_box, text="Записать скорость",
                   command=lambda: self.write_link_setting("baud")).pack(side="left", padx=(10, 0))

        ttk.Label(self.comm_frame, text="Протокол").grid(row=1, column=0, padx=6, pady=5, sticky="w")
        ttk.Combobox(self.comm_frame, textvariable=self.new_protocol_var, width=14, state="readonly",
                     values=["FT1.2", "Modbus RTU"]).grid(row=1, column=1, sticky="w")
        ttk.Button(self.comm_frame, text="Записать протокол", width=18,
                   command=self.write_protocol).grid(row=1, column=2, padx=(12, 5))

        ttk.Label(self.comm_frame,
                  text="Изменения адреса или скорости требуют переподключения.",
                  foreground="gray").grid(row=1, column=3, columnspan=3, sticky="w", padx=14)

    def _set_controls_busy(self, busy):
        self.busy = busy
        state = "disabled" if busy else "normal"
        self.connect_btn.configure(state=state)
        if not self.scanning:
            self.scan_btn.configure(state=state)

    def refresh_ports(self):
        if list_ports is None:
            self.port_combo["values"] = []
            self.log("Не установлен pyserial: pip install pyserial")
            return
        ports = [p.device for p in list_ports.comports()]
        self.port_combo["values"] = ports
        if ports and not self.port_var.get():
            self.port_var.set(ports[0])

    def log(self, message):
        self._log_any_thread(message)

    def _log_any_thread(self, message):
        # Вызывается и из фонового потока: Tk здесь трогать нельзя.
        self.log_queue.put((time.time(), message))

    def _flush_logs(self, limit=120):
        batch = []
        try:
            while len(batch) < limit:
                batch.append(self.log_queue.get_nowait())
        except queue.Empty:
            pass
        if not batch:
            return
        if self.recording:
            try:
                for ts, message in batch:
                    self.daily_log.write(ts, message)
            except OSError as exc:
                self.recording = False
                self.save_log_var.set(False)
                self.daily_log.close()
                self.log_queue.put((time.time(), f"Запись журнала остановлена: {exc}"))
        # На экране только события: строки обмена и ошибки опроса видны лишь в файле.
        screen = [(ts, message) for ts, message in batch if not message.startswith(TRACE_PREFIXES)]
        if not screen:
            return
        at_bottom = self.log_text.yview()[1] >= 0.999
        self.log_text.configure(state="normal")
        for ts, message in screen:
            self.log_text.insert("end", f"[{time.strftime('%H:%M:%S', time.localtime(ts))}] {message}\n")
        lines = int(self.log_text.index("end-1c").split(".")[0])
        if lines > LOG_MAX_LINES:
            self.log_text.delete("1.0", f"{lines - LOG_MAX_LINES + 1}.0")
        if at_bottom:
            self.log_text.see("end")
        self.log_text.configure(state="disabled")

    def _apply_poll_period(self):
        # Интервал опроса из поля: целое от POLL_PERIOD_MIN до POLL_PERIOD_MAX;
        # Пустое или неверное значение заменяется прежним значением.
        # Применяется со следующего цикла опроса.
        try:
            value = int(self.poll_period_var.get())
        except ValueError:
            value = int(self.poll_period)
        value = max(POLL_PERIOD_MIN, min(POLL_PERIOD_MAX, value))
        self.poll_period_var.set(str(value))
        self.poll_period = float(value)

    def _on_save_log_toggle(self):
        # Галочка «Записать лог»: папка и файл создаются только при её включении.
        if self.save_log_var.get():
            try:
                path = self.daily_log.open_today()
            except OSError as exc:
                self.save_log_var.set(False)
                self._msg_box("error", "Файл", f"Не удалось создать лог-файл: {exc}")
                return
            self.recording = True
            if self.daily_log.device_title:
                self.daily_log.write_header()
            self.log("Запись лога включена.")
        else:
            self.log("Запись лога отключена.")
            self._flush_logs()
            self.recording = False
            self.daily_log.close()

    def _set_status(self, text):
        self.status_var.set(text)

    def _user_suffix(self):
        return f" / {self.user_text}" if self.user_text else ""

    def _make_address_entry(self, parent, var, width=7):
        vcmd = (self.root.register(self._validate_address_key), "%P")
        entry = ttk.Entry(parent, textvariable=var, width=width,
                          validate="key", validatecommand=vcmd)
        entry.bind("<FocusOut>", lambda _e, v=var: self._clamp_address(v))
        return entry

    @staticmethod
    def _validate_address_key(proposed):
        if proposed == "":
            return True
        if not proposed.isascii() or not proposed.isdigit() or len(proposed) > 3:
            return False
        return int(proposed) <= ADDRESS_MAX

    @staticmethod
    def _clamp_address(var):
        try:
            value = int(var.get())
        except ValueError:
            value = ADDRESS_MIN
        var.set(str(max(ADDRESS_MIN, min(ADDRESS_MAX, value))))

    def _parse_connection_fields(self):
        port = self.port_var.get().strip()
        if not port:
            raise ValueError("Выберите COM-порт.")
        address = int(self.address_var.get())
        baud = int(self.baud_var.get())
        if not ADDRESS_MIN <= address <= ADDRESS_MAX:
            raise ValueError(f"Адрес должен быть от {ADDRESS_MIN} до {ADDRESS_MAX}.")
        if baud not in BAUD_TO_CODE:
            raise ValueError("Недопустимая скорость.")
        return port, address, baud

    def toggle_scan(self):
        if self.scanning:
            self.conn_gen += 1  # Запоздавшие события прерванного сканирования будут отброшены.
            self.scan_stop.set()
            self.transport.close()
            self._stop_scan("Сканирование остановлено.")
            self._set_status("Сканирование остановлено.")
            return
        try:
            port, address, baud = self._parse_connection_fields()
        except Exception as exc:
            self._msg_box("error", "Параметры подключения", str(exc))
            return
        start = address + 1 if address == self.scan_found_address else address
        if start > ADDRESS_MAX:
            start = ADDRESS_MIN
        self.scan_restore = address
        self.scanning = True
        self.scan_stop.clear()
        self.scan_btn.configure(text="Стоп")
        self._set_controls_busy(True)
        self.conn_gen += 1
        gen = self.conn_gen
        self.log(f"Сканирование: поиск прибора с адреса {start} до {ADDRESS_MAX}.")
        self.cmd_queue.put(("scan", gen, port, start, baud))

    def _stop_scan(self, message=None):
        self.scanning = False
        self.scan_btn.configure(text="Скан")
        self._set_controls_busy(False)
        if message:
            self.log(message)

    def on_disconnect_click(self):
        if self.scanning:
            self.scan_stop.set()
            self._stop_scan("Сканирование остановлено.")
        self.disconnect()

    def start_connect(self):
        if self.scanning:
            self.scan_stop.set()
            self._stop_scan("Сканирование остановлено.")
        try:
            port, address, baud = self._parse_connection_fields()
        except Exception as exc:
            self._msg_box("error", "Параметры подключения", str(exc))
            return
        self.conn_gen += 1
        gen = self.conn_gen
        self.poll_stop.set()
        self.scan_stop.set()
        self._set_controls_busy(True)
        self._set_status("Пробуем FT1.2…")
        self.cmd_queue.put(("connect", gen, port, address, baud, False))

    def disconnect(self, silent=False):
        self.conn_gen += 1
        self.poll_stop.set()
        self.scan_stop.set()
        self.protocol_mode = None
        self.model = None
        self.session_id = 0
        self._set_controls_busy(False)
        self.cmd_queue.put(("close",))
        if not silent:
            self._set_status("Не подключен.")
            self.root.title("3021 Монитор - не подключен.")
            self.log("Соединение закрыто.")

    def _clear_frame(self, frame):
        for child in frame.winfo_children():
            child.destroy()

    def _build_parameter_controls(self):
        self._clear_frame(self.measure_frame)
        self.measure_rows.clear()
        for col, header in enumerate(self.measure_headers):
            ttk.Label(self.measure_frame, text=header, font=("Segoe UI", 10, "bold")).grid(
                row=0, column=col, padx=12, pady=8, sticky="w"
            )
        if self.model not in MODEL_CONFIG:
            ttk.Label(self.measure_frame, text="Для этой модели карта измерений пока не настроена.").grid(
                row=1, column=0, columnspan=4, sticky="w", padx=12, pady=10
            )
            self._clear_frame(self.coefficients_frame)
            self._clear_frame(self.setpoints_frame)
            self.coefficient_entries.clear()
            self.setpoint_entries.clear()
            self.setting_last_valid.clear()
            return

        cfg = MODEL_CONFIG[self.model]
        for row, (name, reg, unit) in enumerate(cfg["measurements"], start=1):
            ttk.Label(self.measure_frame, text=name).grid(row=row, column=0, padx=12, pady=5, sticky="w")
            value_var, unit_var = tk.StringVar(value="—"), tk.StringVar(value=unit)
            ttk.Label(self.measure_frame, textvariable=value_var, width=10).grid(row=row, column=1, padx=12, sticky="w")
            ttk.Label(self.measure_frame, textvariable=unit_var).grid(row=row, column=2, padx=12, sticky="w")
            self.measure_rows[name] = (value_var, unit_var, reg, unit)

        self._clear_frame(self.coefficients_frame)
        self._clear_frame(self.setpoints_frame)
        self.coefficient_entries.clear()
        self.setpoint_entries.clear()
        self.setting_last_valid.clear()

        if cfg["coefficients"]:
            for column, (name, reg) in enumerate(cfg["coefficients"]):
                self._add_float_setting(name, reg, 0, column, self.coefficients_frame)
        else:
            ttk.Label(self.coefficients_frame, text="Нет доступных коэффициентов.").pack(anchor="w", padx=8, pady=5)

        if cfg["setpoints"]:
            for row, start in enumerate(range(0, len(cfg["setpoints"]), 2)):
                for column, (name, reg) in enumerate(cfg["setpoints"][start:start + 2]):
                    self._add_float_setting(name, reg, row, column, self.setpoints_frame)
        else:
            ttk.Label(self.setpoints_frame, text="Нет доступных уставок.").pack(anchor="w", padx=8, pady=5)
        self._fit_window()

    def _setting_register(self, modbus_reg):
        if self.protocol_mode == "FT1.2":
            return FT_PARAM_REGISTER.get(modbus_reg)
        return modbus_reg

    def _add_float_setting(self, name, modbus_register, row, column, parent):
        register = self._setting_register(modbus_register)
        line = ttk.Frame(parent)
        left_pad = 50 if column == 1 else 5
        line.grid(row=row, column=column, padx=(left_pad, 5), pady=3, sticky="w")
        title = DISPLAY_NAMES.get(name, name)
        shown = "—" if register is None else register
        ttk.Label(line, text=f"{title} (рег. {shown})", width=16).pack(side="left")
        ttk.Label(line, text=POWER_SETPOINT_UNITS.get(name, ""), width=3).pack(side="left")
        var = tk.StringVar()
        signed = name in SIGNED_SETTINGS
        decimals = setting_decimals(name)

        def _filter(*_args, v=var, s=signed, d=decimals):
            if self._loading_params:
                return
            text = v.get()
            clean = sanitize_number_text(text, s, d)
            if clean != text:
                v.set(clean)

        var.trace_add("write", _filter)
        entry = ttk.Entry(line, textvariable=var, width=10)
        entry.pack(side="left", padx=5)
        btn = ttk.Button(line, text="Записать",
                         command=lambda n=name, r=register, v=var: self.write_float_setting(n, r, v))
        btn.pack(side="left", padx=5)
        if register is None:
            btn.state(["disabled"])
            ttk.Label(line, text="Нет регистра в FT1.2", foreground="gray").pack(side="left", padx=6)
        if name in ("Kt", "Kn"):
            self.coefficient_entries[name] = var
        else:
            self.setpoint_entries[name] = var

    def _check_setpoint(self, name, value):
        unit = POWER_SETPOINT_UNITS.get(name, "")
        limits = SETTING_LIMITS.get(name)
        if limits and not limits[0] <= value <= limits[1]:
            raise SettingInputError(
                f"допустимо от {format_number(limits[0], SETTING_DECIMALS)} до {format_number(limits[1], SETTING_DECIMALS)} {unit}."
            )
        partner = setpoint_partner(name)
        other = self.setpoint_values.get(partner)
        if other is None:
            return
        other_text = format_setting(partner, other)
        if name.endswith(" min") and not value < other:
            raise SettingInputError(f"должна быть меньше {partner} (сейчас {other_text}).")
        if name.endswith(" max") and not value > other:
            raise SettingInputError(f"должна быть больше {partner} (сейчас {other_text}).")

    def write_float_setting(self, name, register, var):
        if self.protocol_mode not in ("Modbus RTU", "FT1.2") or register is None:
            self._msg_box("warning", "Нет связи", "Сначала подключитесь к прибору.")
            return
        title = DISPLAY_NAMES.get(name, name)
        decimals = setting_decimals(name)
        try:
            text = sanitize_number_text(var.get().strip(), name in SIGNED_SETTINGS, decimals)
            try:
                value = float(text.replace(",", "."))
            except ValueError:
                raise SettingInputError("не введено число.")
            if name in NONZERO_SETTINGS and value == 0:
                raise SettingInputError("не может быть равен 0.")
            self._check_setpoint(name, value)
        except SettingInputError as exc:
            self.log(f"Ошибка ввода: {title} {exc}")
            self._msg_box("warning", "Ошибка ввода", f"{title} {exc}")
            prev = self.setting_last_valid.get(name)
            if prev is not None and math.isfinite(prev):
                self._set_entry_silent(var, format_number(prev, decimals))
            return

        self._set_entry_silent(var, format_number(value, decimals))
        self.cmd_queue.put((
            "write_float", self.conn_gen, self.session_id,
            self.protocol_mode, self.address, name, register, value, var
        ))

    def _set_entry_silent(self, var, text):
        self._loading_params = True
        try:
            var.set(text)
        finally:
            self._loading_params = False

    def write_link_setting(self, which):
        try:
            new_address = int(self.new_address_var.get())
            new_baud = int(self.new_baud_var.get())
            if not ADDRESS_MIN <= new_address <= ADDRESS_MAX:
                raise ValueError(f"Адрес должен быть от {ADDRESS_MIN} до {ADDRESS_MAX}.")
            if new_baud not in BAUD_TO_CODE:
                raise ValueError("Недопустимая скорость.")
            if self.protocol_mode not in ("FT1.2", "Modbus RTU"):
                raise RuntimeError("Сначала подключитесь к прибору.")
        except Exception as exc:
            self._msg_box("error", "Параметры связи", str(exc))
            return

        self.cmd_queue.put((
            "write_link", self.conn_gen, self.session_id,
            self.protocol_mode, self.address, which, new_address, new_baud
        ))

    def write_protocol(self):
        target = self.new_protocol_var.get()
        value = 0 if target == "FT1.2" else 1
        if self.protocol_mode is None:
            self._msg_box("warning", "Нет связи", "Сначала подключитесь к прибору.")
            return
        if self.protocol_mode == target:
            self._msg_box("info", "Протокол", "Прибор уже работает по выбранному протоколу.")
            return
        if not self._msg_box(
            "askyesno",
            "Смена протокола",
            f"Переключить прибор на {target}?\nПосле записи текущая связь будет потеряна.",
        ):
            return
        self.cmd_queue.put((
            "write_protocol", self.conn_gen, self.session_id,
            self.protocol_mode, self.address, target, value
        ))

    # -------------------------------------------------------------------------
    # Единый фоновый воркер
    # -------------------------------------------------------------------------

    def _try_connect_once(self, port, address, baud, stop_event, scanning):
        ft_error_text = "Попытка FT1.2 не выполнена."
        ft_log_buffer = []
        try:
            sid = self.transport.open(port, baud, serial.PARITY_EVEN, serial.STOPBITS_ONE, stop_event)
            ft = FT12Client(self.transport, address, sid, logger=ft_log_buffer.append)
            typedev = ft.read_parameter(122)
            model, version = decode_typedev(typedev)
            try:
                user_text = decode_user_data(ft.read_user_data())
            except Exception as exc:
                self._log_any_thread(f"Не удалось прочитать пользовательские данные: {exc}")
                user_text = ""
            params = self._read_params_worker("FT1.2", ft, None, model)
            for line in ft_log_buffer:
                self._log_any_thread(line)
            return {
                "ok": True, "mode": "FT1.2", "sid": sid, "address": address, "baud": baud,
                "port": port, "typedev": typedev, "model": model, "version": version,
                "user_text": user_text, "params": params, "port_error": None,
            }
        except Exception as exc:
            ft_error_text = short_error(exc)
            for line in ft_log_buffer:
                self._log_any_thread(line)
            if not scanning:
                self._log_any_thread(f"FT1.2: {ft_error_text}")
            self.transport.close(signal=False)

        if stop_event.is_set():
            return {"ok": False, "port_error": None, "ft_error": ft_error_text, "mb_error": "прервано"}

        if not scanning:
            self.ui_queue.put(("status", self.conn_gen, "Пробуем Modbus RTU…"))
        try:
            sid = self.transport.open(port, baud, serial.PARITY_NONE, serial.STOPBITS_TWO, stop_event)
            mb = ModbusClient(self.transport, address, sid)
            typedev = mb.read_u16(10)
            model, version = decode_typedev(typedev)
            try:
                user_text = decode_user_data(mb.read_user_data())
            except Exception as exc:
                self._log_any_thread(f"Не удалось прочитать пользовательские данные: {exc}")
                user_text = ""
            params = self._read_params_worker("Modbus RTU", None, mb, model) if model else {}
            return {
                "ok": True, "mode": "Modbus RTU", "sid": sid, "address": address, "baud": baud,
                "port": port, "typedev": typedev, "model": model, "version": version,
                "user_text": user_text, "params": params, "port_error": None,
            }
        except Exception as mb_error:
            self.transport.close()
            port_err = mb_error if is_port_failure(mb_error) else None
            return {
                "ok": False, "port_error": port_err,
                "ft_error": ft_error_text, "mb_error": short_error(mb_error),
            }

    def _read_params_worker(self, mode, ft, mb, model):
        result = {}
        cfg = MODEL_CONFIG.get(model)
        if not cfg:
            return result
        for name, mb_reg in cfg["coefficients"] + cfg["setpoints"]:
            reg = FT_PARAM_REGISTER.get(mb_reg) if mode == "FT1.2" else mb_reg
            if reg is None:
                continue
            try:
                val = ft.read_float_parameter(reg) if mode == "FT1.2" else mb.read_float(reg)
                if math.isfinite(val):
                    result[name] = val
            except Exception as exc:
                self._log_any_thread(f"Не удалось прочитать {name}: {exc}")
        return result

    def _new_poll(self, gen, sid, address, model, stop_event):
        rows = [(name, reg) for name, reg, _unit in MODEL_CONFIG[model]["measurements"]]
        return {"gen": gen, "sid": sid, "address": address, "rows": rows,
                "stop": stop_event, "errors": 0, "cycle_start": float("-inf"), "duration": 0.0}

    def _poll_cycle(self, poll):
        # Один цикл опроса. Возвращает False, если опрос нужно прекратить.
        try:
            mb = ModbusClient(self.transport, poll["address"], poll["sid"])
            values = {}
            for name, reg in poll["rows"]:
                if poll["stop"].is_set():
                    return False
                val = mb.read_float(reg)
                if not math.isfinite(val):
                    raise ValueError(f"{name}: получено некорректное значение.")
                values[name] = val
            poll["errors"] = 0
            self.ui_queue.put(("poll_ok", poll["gen"], values))
            return True
        except Exception as exc:
            if poll["stop"].is_set() or self.worker_stop.is_set():
                return False
            poll["errors"] += 1
            reason = short_error(exc)
            count = min(poll["errors"], POLL_ERROR_LIMIT)
            self._log_any_thread(f"Ошибка опроса ({count}/{POLL_ERROR_LIMIT}): {reason}")
            if is_port_failure(exc) or poll["errors"] >= POLL_ERROR_LIMIT:
                self.transport.close()
                self.ui_queue.put(("conn_lost", poll["gen"], reason))
                return False
            self.ui_queue.put(("poll_err", poll["gen"], count))
            return True

    def _io_worker(self):
        # Единый поток обмена с прибором. Опрос идёт между командами (а не вместо них),
        # поэтому запись уставок работает и при активном опросе Modbus.
        poll = None
        while not self.worker_stop.is_set():
            try:
                cmd = self.cmd_queue.get(timeout=0.05 if poll else 0.1)
            except queue.Empty:
                cmd = None

            if cmd is not None:
                op = cmd[0]
                if op == "quit":
                    self.transport.close()
                    return
                if op in ("close", "connect", "scan"):
                    poll = None  # Закрытие или новое подключение: прежний опрос не нужен.
                if op == "close":
                    self.transport.close()
                    continue

                if op == "connect":
                    _, gen, port, address, baud, scanning = cmd
                    stop_ev = threading.Event()
                    self.poll_stop = stop_ev
                    res = self._try_connect_once(port, address, baud, stop_ev, scanning)
                    self.ui_queue.put(("connect_result", gen, scanning, res))
                    if res["ok"] and res["mode"] == "Modbus RTU" and res["model"] in MODEL_CONFIG:
                        poll = self._new_poll(gen, res["sid"], address, res["model"], stop_ev)

                elif op == "scan":
                    _, gen, port, start, baud = cmd
                    found_res = None
                    stop_reason = None
                    stop_ev = None
                    for addr in range(start, ADDRESS_MAX + 1):
                        if self.scan_stop.is_set() or self.worker_stop.is_set():
                            break
                        self.ui_queue.put(("scan_addr", gen, addr))
                        stop_ev = threading.Event()
                        self.poll_stop = stop_ev
                        res = self._try_connect_once(port, addr, baud, stop_ev, scanning=True)
                        if res["ok"]:
                            found_res = res
                            break
                        if res["port_error"] is not None:
                            stop_reason = f"Сканирование остановлено: порт недоступен ({short_error(res['port_error'])})."
                            break
                    self.ui_queue.put(("scan_done", gen, found_res, stop_reason))
                    if found_res and found_res["mode"] == "Modbus RTU" and found_res["model"] in MODEL_CONFIG:
                        poll = self._new_poll(gen, found_res["sid"], found_res["address"], found_res["model"], stop_ev)

                elif op == "setup_model":
                    # Модель выбрана вручную: читаем параметры и запускаем опрос.
                    _, gen, sid, mode, addr, model = cmd
                    params = {}
                    try:
                        if mode == "FT1.2":
                            ft = FT12Client(self.transport, addr, sid, logger=self._log_any_thread)
                            params = self._read_params_worker(mode, ft, None, model)
                        else:
                            mb = ModbusClient(self.transport, addr, sid)
                            params = self._read_params_worker(mode, None, mb, model)
                    except Exception as exc:
                        self._log_any_thread(f"Не удалось прочитать параметры: {short_error(exc)}")
                    self.ui_queue.put(("params_loaded", gen, params))
                    if mode == "Modbus RTU" and model in MODEL_CONFIG and gen == self.conn_gen:
                        poll = self._new_poll(gen, sid, addr, model, self.poll_stop)

                elif op == "write_float":
                    _, gen, sid, mode, addr, name, reg, value, var = cmd
                    try:
                        if mode == "FT1.2":
                            ft = FT12Client(self.transport, addr, sid, logger=self._log_any_thread)
                            ft.write_float_parameter(reg, value)
                            readback = ft.read_float_parameter(reg)
                        else:
                            mb = ModbusClient(self.transport, addr, sid)
                            mb.write_float(reg, value)
                            readback = mb.read_float(reg)
                        self.ui_queue.put(("write_float_ok", gen, name, value, readback, var))
                    except Exception as exc:
                        self.ui_queue.put(("write_err", gen, "Ошибка записи", name, exc, is_port_failure(exc)))

                elif op == "write_link":
                    _, gen, sid, mode, addr, which, new_addr, new_baud = cmd
                    try:
                        if mode == "FT1.2":
                            ft = FT12Client(self.transport, addr, sid, logger=self._log_any_thread)
                            reg = 151 if which == "address" else 152
                            val = new_addr if which == "address" else BAUD_TO_CODE[new_baud]
                            ft.write_parameter(reg, val)
                        else:
                            mb = ModbusClient(self.transport, addr, sid)
                            mb.write_fc21_byte(1 if which == "address" else 2,
                                                new_addr if which == "address" else BAUD_TO_CODE[new_baud],
                                                expect_reply=(which != "baud"))
                        self.transport.close()
                        self.ui_queue.put(("write_link_ok", gen, which, new_addr, new_baud))
                    except Exception as exc:
                        self.ui_queue.put(("write_err", gen, "Ошибка записи параметра связи", which, exc, is_port_failure(exc)))

                elif op == "write_protocol":
                    _, gen, sid, mode, addr, target, value = cmd
                    try:
                        if mode == "FT1.2":
                            ft = FT12Client(self.transport, addr, sid, logger=self._log_any_thread)
                            ft.write_parameter(153, value)
                        else:
                            mb = ModbusClient(self.transport, addr, sid)
                            mb.write_fc21_byte(3, value)
                        self.transport.close()
                        self.ui_queue.put(("write_proto_ok", gen, target))
                    except Exception as exc:
                        self.ui_queue.put(("write_err", gen, "Ошибка смены протокола", target, exc, is_port_failure(exc)))

            if poll is not None:
                if poll["stop"].is_set() or poll["gen"] != self.conn_gen:
                    poll = None
                elif time.monotonic() >= poll["cycle_start"] + max(self.poll_period, poll["duration"]):
                    # Следующий цикл: через интервал из поля (или сразу, если сам цикл длился дольше).
                    # Интервал читается каждый раз, поэтому изменение действует без ожидания старого срока.
                    poll["cycle_start"] = time.monotonic()
                    poll = poll if self._poll_cycle(poll) else None
                    if poll is not None:
                        poll["duration"] = time.monotonic() - poll["cycle_start"]

    # -------------------------------------------------------------------------
    # Обработка событий в главном потоке
    # -------------------------------------------------------------------------

    def _apply_connected(self, res):
        self.protocol_mode = res["mode"]
        self.session_id = res["sid"]
        self.address = res["address"]
        self.baudrate = res["baud"]
        self.model = res["model"]
        self.version = res["version"]
        self.user_text = res["user_text"]
        # Заголовок записей в файле: для какого прибора идут данные.
        self.daily_log.device_title = self.user_text or f"{self.model or 'Прибор'}, адрес {self.address}"
        if self.recording:
            self.daily_log.write_header()

        self.root.title(f"3021 Монитор - {self.model or 'неизвестная модель'}")
        if self.protocol_mode == "FT1.2":
            self._set_status(f"FT1.2{self._user_suffix()} / Только настройки, опрос не доступен.")
            self.log(f"Подключено по протоколу FT1.2 (порт {res['port']}, адрес {self.address}, {self.baudrate} бод, 8E1).")
            self.log(f"FT1.2: TypeDev = 0x{res['typedev']:04X}, Модель-{self.model}, Версия-{self.version}")
        else:
            self._set_status(f"Modbus RTU{self._user_suffix()}")
            self.log(f"Подключено по протоколу Modbus RTU (порт {res['port']}, адрес {self.address}, {self.baudrate} бод, 8N2).")
            self.log(f"Modbus: TypeDev = 0x{res['typedev']:04X}, Модель-{self.model}, Версия-{self.version}")

        self._build_parameter_controls()
        self.new_address_var.set(str(self.address))
        self.new_baud_var.set(str(self.baudrate))
        self.new_protocol_var.set(self.protocol_mode)

        self._apply_params(res["params"])

        if self.model is None:
            self.ask_manual_model()

    def _apply_params(self, params):
        # Показывает прочитанные коэффициенты и уставки в полях ввода.
        self.setpoint_values.clear()
        self.setting_last_valid.clear()
        self._loading_params = True
        try:
            for name, val in params.items():
                self.setting_last_valid[name] = val
                if setpoint_partner(name) is not None:
                    self.setpoint_values[name] = val
                var = self.coefficient_entries.get(name) or self.setpoint_entries.get(name)
                if var is not None:
                    var.set(format_number(val, setting_decimals(name)))
        finally:
            self._loading_params = False

    def ask_manual_model(self):
        win = tk.Toplevel(self.root)
        win.title("Выбор модели")
        win.transient(self.root)
        win.resizable(False, False)
        ttk.Label(win, text="Не удалось распознать модель автоматически.\nВыберите модель прибора:").pack(padx=15, pady=10)
        var = tk.StringVar(value="CP3021")
        combo = ttk.Combobox(win, textvariable=var, state="readonly",
                             values=list(MODEL_CONFIG), width=18)
        combo.pack(padx=15, pady=5)

        def apply():
            self.model = var.get()
            self.root.title(f"3021 Монитор - {self.model}")
            self._build_parameter_controls()
            self.cmd_queue.put(("setup_model", self.conn_gen, self.session_id,
                                self.protocol_mode, self.address, self.model))
            win.destroy()

        ttk.Button(win, text="Применить", command=apply).pack(pady=10)
        self._center_window(win)
        win.grab_set()

    def _process_queue(self):
        self._flush_logs()
        try:
            while True:
                ev = self.ui_queue.get_nowait()
                try:
                    self._handle_event(ev)
                except Exception as exc:  # Ошибка в одном событии не должна останавливать разбор очереди.
                    self.log(f"Ошибка обработки события: {exc}")
        except queue.Empty:
            pass
        self._flush_logs()
        self.root.after(50, self._process_queue)

    def _handle_event(self, ev):
        kind = ev[0]
        if kind == "status":
            _, gen, text = ev
            if gen == self.conn_gen:
                self._set_status(text)

        elif kind == "connect_result":
            _, gen, scanning, res = ev
            if gen != self.conn_gen:
                return
            self._set_controls_busy(False)
            if res["ok"]:
                self._apply_connected(res)
            elif not scanning:
                self._set_status("Не удалось подключиться.")
                self.root.title("3021 Монитор - не подключен.")
                self.log(f"Modbus: {res['mb_error']}")
                self._msg_box(
                    "error", "Нет связи",
                    f"Не удалось подключиться.\n\n"
                    f"FT1.2: {res['ft_error']}\nModbus: {res['mb_error']}",
                )

        elif kind == "scan_addr":
            _, gen, addr = ev
            if gen == self.conn_gen and self.scanning:
                self.address_var.set(str(addr))
                self._set_status(f"Сканируем адрес: {addr}")

        elif kind == "scan_done":
            _, gen, found_res, stop_reason = ev
            if gen != self.conn_gen:
                return
            if found_res:
                self.scan_found_address = found_res["address"]
                self._stop_scan(f"Сканирование: прибор найден по адресу {found_res['address']}.")
                self._apply_connected(found_res)
            elif stop_reason:
                self.address_var.set(str(self.scan_restore))
                self._stop_scan(stop_reason)
                self._set_status(stop_reason)
            else:
                self.address_var.set(str(self.scan_restore))
                msg = f"Сканирование завершено: приборов не найдено (до адреса {ADDRESS_MAX})."
                self._stop_scan(msg)
                self._set_status(msg)

        elif kind == "poll_ok":
            _, gen, values = ev
            if gen != self.conn_gen:
                return
            for name, value in values.items():
                row = self.measure_rows.get(name)
                if not row:
                    continue
                value_var, unit_var, _reg, unit = row
                if unit in POWER_UNITS:
                    text, shown_unit = scale_power(value, unit)
                    value_var.set(text)
                    unit_var.set(shown_unit)
                else:
                    value_var.set(f"{round(value, 2) + 0.0:.2f}")
            self._set_status(f"Modbus RTU{self._user_suffix()} / Опрос активен.")

        elif kind == "poll_err":
            _, gen, count = ev
            if gen == self.conn_gen:
                self._set_status(f"Связь потеряна - прибор не отвечает {count}/{POLL_ERROR_LIMIT}")

        elif kind == "conn_lost":
            _, gen, reason = ev
            if gen == self.conn_gen:
                self.log(f"Связь потеряна: {reason}")
                self.disconnect(silent=True)
                for value_var, unit_var, _reg, unit in self.measure_rows.values():
                    value_var.set("—")
                    unit_var.set(unit)
                self.root.title("3021 Монитор - не подключен.")
                self._set_status("Связь потеряна. Проверьте кабель и COM-порт, затем нажмите «Подключить».")

        elif kind == "write_float_ok":
            _, gen, name, value, readback, var = ev
            if gen != self.conn_gen:
                return
            title = DISPLAY_NAMES.get(name, name)
            if math.isfinite(readback):
                self.setting_last_valid[name] = readback
                if setpoint_partner(name) is not None:
                    self.setpoint_values[name] = readback
            tol = max(1e-6, abs(value) * 1e-6)
            if math.isfinite(readback) and abs(readback - value) <= tol:
                self.log(f"{title} записан и проверен: {format_setting(name, readback)}")
            else:
                self.log(f"{title}: записано {format_setting(name, value)}, прочитано {format_setting(name, readback)} — не совпадает.")
                self._msg_box(
                    "warning", "Запись",
                    f"{title}: отправлено {format_setting(name, value)}, прибор вернул {format_setting(name, readback)}.",
                )

        elif kind == "write_link_ok":
            _, gen, which, new_addr, new_baud = ev
            if gen != self.conn_gen:
                return
            self.disconnect(silent=True)
            self.root.title("3021 Монитор - не подключен.")
            if which == "address":
                self.address_var.set(str(new_addr))
                self._set_status(f"Адрес {new_addr} записан. Нажмите «Подключить».")
                self.log(f"Адрес {new_addr} записан. Подключитесь с новыми настройками.")
            else:
                self.baud_var.set(str(new_baud))
                self._set_status(f"Скорость {new_baud} записана. Нажмите «Подключить».")
                self.log(f"Скорость {new_baud} записана. Подключитесь с новыми настройками.")
        elif kind == "write_proto_ok":
            _, gen, target = ev
            if gen != self.conn_gen:
                return
            self.disconnect(silent=True)
            self.root.title("3021 Монитор - не подключен.")
            self.log(f"Протокол переключён на {target}. Подключитесь с новыми настройками.")
            self._set_status(f"Протокол переключён на {target}. Нажмите «Подключить».")

        elif kind == "write_err":
            _, gen, title, _ctx, exc, port_fail = ev
            if gen != self.conn_gen:
                return
            msg = short_error(exc)
            self.log(f"{title}: {msg}")
            if port_fail:
                self.disconnect(silent=True)
                self._set_status("Связь потеряна. Проверьте кабель и COM-порт.")
            self._msg_box("error", title, msg)

        elif kind == "params_loaded":
            _, gen, params = ev
            if gen == self.conn_gen:
                self._apply_params(params)

    def on_close(self):
        self._flush_logs()
        self.daily_log.close()
        self.conn_gen += 1
        self.poll_stop.set()
        self.scan_stop.set()
        self.worker_stop.set()
        self.transport.close()
        self.cmd_queue.put(("quit",))
        self.worker_thread.join(timeout=0.5)
        self.root.destroy()


def enable_dpi_awareness():
    if sys.platform != "win32":
        return
    import ctypes
    try:
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("3021.monitor")
    except Exception:
        pass
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass


def main():
    enable_dpi_awareness()
    root = tk.Tk()
    MonitorApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()