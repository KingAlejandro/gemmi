// Copyright Global Phasing Ltd.

#include "gemmi/ddl.hpp"
#include "gemmi/numb.hpp"  // for as_number
#include <cstdint>   // for uint32_t, uint64_t
#include <cmath>      // for INFINITY
#include <algorithm>  // for find
#include <utility>    // for pair

namespace gemmi { namespace cif {

namespace {

std::string br(const cif::Block& block) {
  return "[" + block.name + "] ";
}

enum class Trinary : char { Unset, Yes, No };

// Returns after-dot position if all tags have the same category, otherwise 0.
size_t common_category(const std::vector<std::string>& v) {
  if (v.empty())
    return 0;
  size_t dot = v[0].find('.');
  if (dot == std::string::npos)
    return 0;
  for (size_t i = 1; i < v.size(); ++i)
    if (v[i].compare(0, dot+1, v[0], 0, dot+1) != 0)
      return 0;
  return dot+1;
}

std::string tags_as_str(const std::vector<std::string>& v) {
  if (v.empty())
    return "";
  std::string s = v[0];
  size_t pos = common_category(v);
  for (size_t i = 1; i < v.size(); ++i) {
    s += '+';
    s += v[i].substr(pos);
  }
  return s;
}

std::string row_as_string(cif::Table::Row row) {
  return gemmi::join_str(row, '\v', [](const std::string& v) {
      return cif::is_null(v) ? std::string(1, '\0') : cif::as_string(v);
  });
}

// For a single, unquoted canonical decimal key, exact string equality is
// equivalent to integer equality. Bound the bitmap relative to the row count
// and retry the ordinary check if any value lies outside that domain.
bool check_dense_unique_key(const cif::Loop& loop, size_t column,
                            size_t& first_duplicate, int& duplicates) {
  const size_t max_domain = size_t(1) << 28;
  const size_t domain = 4 * std::min(loop.length(), max_domain / 4);
  std::vector<uint64_t> seen;
  int count = 0;
  size_t first = 0;
  for (size_t row = 0; row < loop.values.size(); row += loop.width()) {
    const std::string& value = loop.values[row + column];
    if (value.empty() || value.size() > 9 || (value.size() > 1 && value[0] == '0'))
      return false;
    uint32_t number = 0;
    for (char c : value) {
      if (!gemmi::is_digit(c))
        return false;
      number = number * 10 + (c - '0');
    }
    if (number >= domain)
      return false;
    if (seen.empty())
      seen.resize((domain + 63) / 64);
    uint64_t& word = seen[number / 64];
    uint64_t bit = uint64_t(1) << (number % 64);
    if ((word & bit) && count++ == 0)
      first = row;
    word |= bit;
  }
  first_duplicate = first;
  duplicates = count;
  return true;
}

bool value_in_enumeration(const std::string& raw,
                          const std::vector<std::string>& allowed, bool ignore_case = false) {
  auto contains = [&](const std::string& value) {
    return gemmi::in_vector(value, allowed) ||
           (ignore_case && gemmi::in_vector_f([&](const std::string& item) {
              return item.size() == value.size() &&
                     std::equal(item.begin(), item.end(), value.begin(), gemmi::isame);
            }, allowed));
  };
  if (!raw.empty() && (raw[0] == '"' || raw[0] == '\'' || raw[0] == ';'))
    return contains(cif::as_string(raw));
  return contains(raw);  // the caller already skipped bare nulls
}

// Two or three signed canonical decimal fields can fit in one integer key.
// Each field has a fixed width. Lexical variants use the joined-string path.
bool append_integer_key(const std::string& value, unsigned bits, uint64_t& key) {
  const bool negative = !value.empty() && value[0] == '-';
  size_t i = negative ? 1 : 0;
  if (i == value.size() ||
      (value[i] == '0' && (negative || i + 1 != value.size())))
    return false;
  const uint64_t limit = uint64_t(1) << (bits - 1);
  uint64_t number = 0;
  for (; i != value.size(); ++i) {
    if (!gemmi::is_digit(value[i]))
      return false;
    number = number * 10 + (value[i] - '0');
    if (number >= limit + negative)
      return false;
  }
  key = (key << bits) | (2 * number - negative);
  return true;
}

bool check_integer_tuple_keys(const cif::Loop& loop, const std::vector<int>& columns,
                              size_t& first_duplicate, int& duplicates) {
  if (columns.size() < 2 || columns.size() > 3)
    return false;
  const unsigned bits = 64 / columns.size();
  const size_t nrows = loop.length();
  const size_t width = loop.width();
  const uint64_t empty = ~uint64_t(0);
  std::vector<uint64_t> seen;
  size_t mask = 0;
  unsigned shift = 0;
  bool has_empty = false;
  int count = 0;
  size_t first = 0;
  for (size_t row = 0; row < loop.values.size(); row += width) {
    uint64_t key = 0;
    for (int column : columns)
      if (!append_integer_key(loop.values[row + column], bits, key))
        return false;
    if (key == empty) {
      if (has_empty && count++ == 0)
        first = row;
      has_empty = true;
      continue;
    }
    if (seen.empty()) {
      size_t cap = 16;
      unsigned log2_cap = 4;
      while (cap < nrows * 2 && cap <= seen.max_size() / 2) {
        cap *= 2;
        ++log2_cap;
      }
      if (cap < nrows * 2)
        return false;
      seen.assign(cap, empty);
      mask = cap - 1;
      shift = 64 - log2_cap;
    }
    size_t i = static_cast<size_t>((key * 11400714819323198485ULL) >> shift);
    for (; ; i = (i + 1) & mask) {
      if (seen[i] == empty) {
        seen[i] = key;
        break;
      }
      if (seen[i] == key) {
        if (count++ == 0)
          first = row;
        break;
      }
    }
  }
  first_duplicate = first;
  duplicates = count;
  return true;
}

// values are short, a loop is faster than a call to memcmp
bool same_bytes(const char* a, size_t len, const char* b, size_t len2) {
  if (len != len2)
    return false;
  for (size_t i = 0; i != len; ++i)
    if (a[i] != b[i])
      return false;
  return true;
}

bool same_raw(const std::string& a, const std::string& b) {
  return same_bytes(a.data(), a.size(), b.data(), b.size());
}

// Borrow the bytes of as_string(v), or return nullptr for a lone quote.
const char* value_bytes(const std::string& v, size_t* len) {
  *len = 0;
  if (v.empty() || cif::is_null(v))
    return v.data();
  size_t trim = 0;
  if (v[0] == '"' || v[0] == '\'')
    trim = 2;
  else if (v[0] == ';' && v.size() > 2 && v[v.size() - 2] == '\n')
    trim = v[v.size() - 3] == '\r' ? 4 : 3;
  if (trim > v.size())
    return nullptr;
  *len = v.size() - trim;
  return v.data() + (trim != 0 ? 1 : 0);
}

// The set borrows column strings, which must remain unchanged while in use.
class BorrowedValueSet {
public:
  bool insert(const std::string& v, const char* p, size_t len) {
    if (slots_.empty())
      slots_.resize(16, Slot{nullptr, 0});
    size_t h = hash(p, len);
    Slot& slot = find_slot(p, len, h);
    if (slot.value != nullptr)
      return true;
    if (size_ == slots_.size() / 2 && slots_.size() > slots_.max_size() / 2)
      return false;
    slot = Slot{&v, h};
    if (++size_ > slots_.size() / 2)
      grow();
    return true;
  }
  bool contains(const char* p, size_t len) {
    return !slots_.empty() && find_slot(p, len, hash(p, len)).value != nullptr;
  }
  size_t slot_bytes() const { return slots_.capacity() * sizeof(Slot); }
private:
  struct Slot {
    const std::string* value;
    size_t hash;
  };
  std::vector<Slot> slots_;
  size_t size_ = 0;

  static size_t hash(const char* p, size_t len) {
    size_t h = 2166136261U;  // FNV-1a
    for (size_t i = 0; i != len; ++i)
      h = (h ^ (unsigned char) p[i]) * 16777619U;
    return h ^ (h >> 15);  // FNV-1a mixes only upwards, the low bits are used here
  }
  Slot& find_slot(const char* p, size_t len, size_t h) {
    size_t mask = slots_.size() - 1;
    for (size_t i = h & mask; ; i = (i + 1) & mask) {
      Slot& slot = slots_[i];
      if (slot.value == nullptr)
        return slot;
      if (slot.hash == h) {
        size_t len2;
        const char* candidate = value_bytes(*slot.value, &len2);
        if (same_bytes(p, len, candidate, len2))
          return slot;
      }
    }
  }
  void grow() {
    std::vector<Slot> old(2 * slots_.size(), Slot{nullptr, 0});
    old.swap(slots_);
    size_t mask = slots_.size() - 1;
    for (const Slot& slot : old)
      if (slot.value != nullptr) {
        size_t i = slot.hash & mask;
        while (slots_[i].value != nullptr)
          i = (i + 1) & mask;
        slots_[i] = slot;
      }
  }
};

bool add_parent_values(cif::Column parents, BorrowedValueSet& parent_set) {
  const std::string* prev = nullptr;
  size_t len;
  for (const std::string& parent : parents) {
    if (!cif::is_null(parent) && !(prev && same_raw(*prev, parent))) {
      const char* p = value_bytes(parent, &len);
      if (p == nullptr || !parent_set.insert(parent, p, len))
        return false;
    }
    prev = &parent;
  }
  return true;
}

// Leave the outputs untouched if the caller needs to use the original path.
bool count_missing_values(BorrowedValueSet& parent_set, cif::Column children,
                          int& missing_counter, std::string& first_missing) {
  const std::string* prev = nullptr;
  size_t len;
  int counter = 0;
  const std::string* first = nullptr;
  bool missing = false;
  for (const std::string& child : children) {
    if (!(prev && same_raw(*prev, child))) {
      missing = false;
      if (!cif::is_null(child)) {
        const char* p = value_bytes(child, &len);
        if (p == nullptr)
          return false;
        missing = !parent_set.contains(p, len);
      }
    }
    prev = &child;
    if (missing && counter++ == 0)
      first = &child;
  }
  missing_counter = counter;
  if (first)
    first_missing = cif::as_string(*first);
  return true;
}

class Ddl1Rules {
public:
  Ddl1Rules(cif::Block& b) {
    if (const std::string* list = b.find_value("_list")) {
      if (*list == "yes")
        is_list_ = Trinary::Yes;
      else if (*list == "no")
        is_list_ = Trinary::No;
    }
    if (const std::string* type = b.find_value("_type"))
      if (*type == "numb")
        numb_only_ = true;
    /*
    // Hypothetically, _type_conditions could be a list, but it never is.
    // It is commented out b/c we don't check esd/su - should we?
    const std::string* conditions = b.find_value("_type_conditions");
    if (conditions)
      has_su_ = (*conditions == "esd" || *conditions == "su");
    */
    const std::string* range = b.find_value("_enumeration_range");
    if (range) {
      size_t colon_pos = range->find(':');
      if (colon_pos != std::string::npos) {
        std::string low = range->substr(0, colon_pos);
        std::string high = range->substr(colon_pos+1);
        range_low_ = low.empty() ? -INFINITY : cif::as_number(low);
        range_high_ = high.empty() ? INFINITY : cif::as_number(high);
        has_range_ = true;
      }
    }
    for (const std::string& e : b.find_values("_enumeration"))
      enumeration_.emplace_back(cif::as_string(e));
  }

  // takes raw value
  bool validate_value(const std::string& value, std::string* msg) const {
    if (cif::is_null(value))
      return true;

    double x = 0;
    if (numb_only_ || has_range_)
      x = cif::as_number(value);

    if (numb_only_ && std::isnan(x)) {
      if (msg)
        *msg = "expected number, got: " + value;
      return false;
    }

    if (has_range_ && (x < range_low_ || x > range_high_)) {
      if (msg)
        *msg = "value out of expected range: " + value;
      return false;
    }

    if (!enumeration_.empty()) {
      if (!value_in_enumeration(value, enumeration_)) {
        if (msg) {
          *msg = value + " is not one of the allowed values:";
          for (const std::string& e : enumeration_)
            *msg += "\n  " + e;
        }
        return false;
      }
    }
    return true;
  }

  Trinary is_list() const { return is_list_; }

private:
  Trinary is_list_ = Trinary::Unset; // _list yes
  bool has_range_ = false;
  bool numb_only_ = false;
  double range_low_;
  double range_high_;
  std::vector<std::string> enumeration_;
  // type_construct regex - it is rarely used, ignore for now
  // type_conditions seq - seems to be never used, ignore it
  // For now we don't check at all relational attributes, i.e.
  // _category, _list_* and _related_*
};


// Fast exact syntax check for simple decimal numbers that cannot overflow
// or underflow double. Anything else falls back to cif::as_number().
bool is_simple_numb(const std::string& s) {
  const size_t n = s.size();
  if (n == 0 || n > 300)
    return false;
  const char* p = s.data();
  size_t i = (p[0] == '-' || p[0] == '+') ? 1 : 0;
  bool has_digit = false;
  bool has_dot = false;
  for (; i != n; ++i) {
    unsigned char c = static_cast<unsigned char>(p[i]);
    if (static_cast<unsigned char>(c - '0') <= 9) {
      has_digit = true;
    } else if (c == '.' && !has_dot) {
      has_dot = true;
    } else {
      return false;
    }
  }
  return has_digit;
}

// Parse a positive single-bracket awk regex of the form [...]* or [...]+
// into a 256-bit lookup table. Returns false on any syntax that is not a
// straightforward ASCII character class, so the caller keeps std::regex.
bool parse_fast_charset(const std::string& re_str, uint64_t bits[4], bool& allow_empty) {
  if (re_str.size() < 4 || re_str[0] != '[' ||
      re_str[re_str.size() - 2] != ']' ||
      (re_str.back() != '*' && re_str.back() != '+'))
    return false;
  if (re_str[1] == '^')
    return false;
  bits[0] = bits[1] = bits[2] = bits[3] = 0;
  allow_empty = (re_str.back() == '*');
  const size_t end = re_str.size() - 2;
  auto decode = [&](size_t& idx, bool allow_rbracket, unsigned char& out) -> bool {
    if (idx >= end)
      return false;
    unsigned char c = static_cast<unsigned char>(re_str[idx]);
    if (c == 0 || c >= 0x80)
      return false;
    if (c == ']' && !allow_rbracket)
      return false;
    if (c == '[' && idx + 1 < end &&
        (re_str[idx + 1] == ':' || re_str[idx + 1] == '.' || re_str[idx + 1] == '='))
      return false;
    if (c == '\\') {
      if (idx + 1 >= end)
        return false;
      char e = re_str[++idx];
      switch (e) {
        case 'n': out = '\n'; break;
        case 't': out = '\t'; break;
        case 'r': out = '\r'; break;
        case 'v': out = '\v'; break;
        case 'f': out = '\f'; break;
        case '\\': case ']': case '-': case '^': case '[': case '/':
          out = static_cast<unsigned char>(e);
          break;
        default:
          return false;
      }
      ++idx;
      return true;
    }
    out = c;
    ++idx;
    return true;
  };
  auto set_bit = [&](unsigned char c) {
    bits[c >> 6] |= uint64_t(1) << (c & 63);
  };
  size_t i = 1;
  while (i < end) {
    unsigned char c1 = 0;
    if (!decode(i, i == 1, c1))
      return false;
    if (i + 1 < end && re_str[i] == '-') {
      ++i;
      unsigned char c2 = 0;
      if (!decode(i, false, c2))
        return false;
      bool valid_range = (c1 >= 'A' && c2 <= 'Z' && c1 <= c2) ||
                         (c1 >= 'a' && c2 <= 'z' && c1 <= c2) ||
                         (c1 >= '0' && c2 <= '9' && c1 <= c2);
      if (!valid_range)
        return false;
      for (unsigned char c = c1; c <= c2; ++c)
        set_bit(c);
    } else {
      set_bit(c1);
    }
  }
  return true;
}

inline bool matches_charset(const char* p, size_t len,
                            const uint64_t bits[4], bool allow_empty) {
  if (len == 0)
    return allow_empty;
  for (size_t i = 0; i != len; ++i) {
    unsigned char c = static_cast<unsigned char>(p[i]);
    if ((bits[c >> 6] & (uint64_t(1) << (c & 63))) == 0)
      return false;
  }
  return true;
}

class Ddl2Rules {
public:
  Ddl2Rules(cif::Block& b, const Ddl* ddl, const std::string& tag,
            const uint64_t* (*find_fast)(const Ddl*, const std::string&, bool&) = nullptr,
            bool defer_undef_log = false) {
    std::string item_type_code = "_item_type.code";
    std::string item_range = "_item_range.";
    std::string item_enumeration_value = "_item_enumeration.value";
    if (ddl->use_deposition_checks) {
      if (b.find_value("_pdbx_item_type.code"))
        item_type_code = "_pdbx_item_type.code";
      if (b.find_values("_pdbx_item_range.minimum"))
        item_range = "_pdbx_item_range.";
      if (b.find_values("_pdbx_item_enumeration.value"))
        item_enumeration_value = "_pdbx_item_enumeration.value";
    }
    if (const std::string* code = b.find_value(item_type_code)) {
      type_code_ = cif::as_string(*code);
      is_float_ = (type_code_ == "float");
      // Preserve the legacy rule: the integer type alone never rejects a value.
      if (!is_float_ && type_code_ != "int") {
        auto it = ddl->regexes().find(type_code_);
        if (it != ddl->regexes().end()) {
          re_ = &it->second;
          if (find_fast)
            fast_bits_ = find_fast(ddl, type_code_, fast_allow_empty_);
        } else {
          has_undef_type_ = true;
          if (!defer_undef_log)
            ddl->logger.mesg("Bad DDL2: ", tag, " has undefined type: ", type_code_);
        }
      }
    }
    for (auto row : b.find(item_range, {"minimum", "maximum"}))
      range_.emplace_back(cif::as_number(row[0], -INFINITY),
                          cif::as_number(row[1], +INFINITY));
    for (const std::string& e : b.find_values(item_enumeration_value))
      enumeration_.emplace_back(cif::as_string(e));
    icase_ = (type_code_[0] == 'u');
    /* we could check for esd without value
    for (auto row : b.find("_item_related.", {"related_name", "function_code"})) {
      if (row[1] == "associated_value")
        associated_value_ = row.str(0);
    }
    */
  }

  bool has_undef_type() const { return has_undef_type_; }
  bool is_noop() const {
    return !is_float_ && range_.empty() && enumeration_.empty() && !re_;
  }
  bool is_simple_float() const {
    return is_float_ && range_.empty() && enumeration_.empty() && !re_;
  }
  bool is_simple_charset() const {
    return !is_float_ && range_.empty() && enumeration_.empty() && fast_bits_ != nullptr;
  }

  // Fast check for simple charset; returns 1=valid, 0=invalid, -1=lone quote.
  int check_simple_charset(const std::string& value) const {
    if (cif::is_null(value))
      return 1;
    size_t len;
    const char* p = value_bytes(value, &len);
    if (p == nullptr)
      return -1;
    return matches_charset(p, len, fast_bits_, fast_allow_empty_) ? 1 : 0;
  }

  bool check_simple_float(const std::string& value) const {
    if (cif::is_null(value))
      return true;
    return is_simple_numb(value) || !std::isnan(cif::as_number(value));
  }

  std::string float_error_msg(const std::string& value) const {
    return "expected number, got: " + value;
  }

  std::string regex_error_msg(const std::string& value) const {
    return value + " does not match the " + type_code_ + " regex";
  }

  // takes raw value
  bool validate_value(const std::string& value, std::string& msg) const {
    if (cif::is_null(value))
      return true;
    if (is_float_ && range_.empty()) {
      if (!is_simple_numb(value) && std::isnan(cif::as_number(value))) {
        msg = "expected number, got: " + value;
        return false;
      }
    } else if (is_float_ || !range_.empty()) {
      double x = cif::as_number(value);
      if (is_float_ && std::isnan(x)) {
        msg = "expected number, got: " + value;
        return false;
      }
      if (!range_.empty()) {
        bool matches = false;
        for (const auto& r : range_)
          if (r.first == r.second ? x == r.first
                                  : r.first < x && x < r.second) {
            matches = true;
            break;
          }
        if (!matches) {
          msg = "value out of expected range: " + value;
          return false;
        }
      }
    }
    if (!enumeration_.empty() && !validate_enumeration(value, msg))
      return false;
    if (re_) {
      size_t len;
      const char* p = value_bytes(value, &len);
      if (p == nullptr)
        (void) cif::as_string(value);  // throws std::length_error on lone quote
      bool matched = fast_bits_ ? matches_charset(p, len, fast_bits_, fast_allow_empty_)
                                : std::regex_match(p, p + len, *re_);
      if (!matched) {
        msg = value + " does not match the " + type_code_ + " regex";
        return false;
      }
    }
    return true;
  }

  bool validate_enumeration(const std::string& val, std::string& msg) const {
    if (value_in_enumeration(val, enumeration_, icase_))
      return true;
    msg = val + " is not one of the allowed values:";
    for (const std::string& e : enumeration_)
      msg += "\n\t" + e;
    return false;
  }

private:
  bool is_float_ = false;
  bool icase_ = false;
  bool fast_allow_empty_ = false;
  bool has_undef_type_ = false;
  const uint64_t* fast_bits_ = nullptr;
  std::vector<std::string> enumeration_;
  std::string type_code_;
  std::vector<std::pair<double, double>> range_;
  const std::regex* re_ = nullptr;
};

std::string major_ver(const std::string &s) {
  return s.substr(0, s.find('.'));
}

} // anonymous namespace

// check if the dictionary name/version correspond to _audit_conform_dict_*
void Ddl::check_audit_conform(const cif::Document& doc) const {
  std::string audit_conform = "_audit_conform.";
  if (major_version == 1)
    audit_conform.back() = '_';  // for _audit_conform_dict_version, etc
  for (const cif::Block& b : doc.blocks) {
    const std::string* raw_name = b.find_value(audit_conform + "dict_name");
    if (!raw_name)
      continue;
    std::string name = cif::as_string(*raw_name);
    if (name != dict_name) {
      logger.note(br(b), "dictionary name mismatch: ", name, " vs ", dict_name);
    } else if (const std::string* dict_ver = b.find_value(audit_conform + "dict_version")) {
      std::string version = cif::as_string(*dict_ver);
      if (version != dict_version) {
        if (logger.threshold >= 7 || major_ver(version) != major_ver(dict_version))
          logger.note(br(b), "conforms to ", name, " ver. ", version,
                      " while DDL has ver. ", dict_version);
      }
    }
  }
}

void Ddl::check_mandatory_items(const cif::Block& b) const {
  // make a list of items in each category in the block
  std::map<std::string, std::vector<std::string>> categories;
  auto add_category = [&](const std::string& tag) {
    if (!find_rules(tag))  // ignore unknown tags
      return;
    size_t pos = tag.find('.');
    if (pos != std::string::npos)
      categories[to_lower(tag.substr(0, pos+1))].push_back(to_lower(tag.substr(pos+1)));
  };
  for (const cif::Item& item : b.items) {
    if (item.type == cif::ItemType::Pair)
      add_category(item.pair[0]);
    else if (item.type == cif::ItemType::Loop)
      for (const std::string& tag : item.loop.tags)
        add_category(tag);
  }

  // go over categories and check if nothing is missing
  for (const auto& cat : categories) {
    size_t n = cat.first.size();
    std::string cat_name = cat.first.substr(1, n-2);
    cif::Block* cat_block = find_rules(cat_name);
    if (!cat_block) { // should not happen
      warn(b, "category not in the dictionary: ", cat_name);
      continue;
    }
    // check context type
    if (use_context)
      if (const std::string* ct = cat_block->find_value("_pdbx_category_context.type"))
        logger.mesg(br(b), "category indicated as ", *ct, ": ", cat_name);
    std::vector<std::string> implicit_items;
    // check mandatory items
    for (auto i = name_index_.lower_bound(cat.first);
         i != name_index_.end() && gemmi::starts_with(i->first, cat.first);
         ++i) {
      for (auto row : i->second->find("_item.", {"name", "mandatory_code"})) {
        // mandatory_code can be one of: yes, not, implicit, implicit-ordinal
        char mc0 = row.str(1)[0];
        if (mc0 == 'y' && iequal(row.str(0), i->first) &&
            !gemmi::in_vector(i->first.substr(n), cat.second))
          warn(b, "missing mandatory tag: ", i->first);
        else if (mc0 == 'i')
          implicit_items.push_back(gemmi::to_lower(row.str(0)));
      }
    }
    // check key items
    for (const std::string& v : cat_block->find_values("_category_key.name")) {
      std::string key = gemmi::to_lower(cif::as_string(v));
      if (!gemmi::starts_with(key, cat.first))
        logger.level<3>("inconsistent dictionary: wrong _category_key for ", cat_name);
      if (!gemmi::in_vector(key.substr(n), cat.second) &&
          // check if the key item is implicit (a feature is used in mmcif_ddl.dic)
          !in_vector(key, implicit_items))
        warn(b, "missing category key: ", key);
    }
  }
}

void Ddl::check_unique_keys_in_loop(const cif::Loop& loop, const Block& block) const {
  const std::string& tag1 = loop.tags[0];
  size_t dot_pos = tag1.find('.');
  std::string cat_name = tag1.substr(1, dot_pos - 1);
  if (cif::Block* cat_block = find_rules(cat_name)) {
    std::vector<int> key_positions;
    for (const std::string& v : cat_block->find_values("_category_key.name")) {
      int key_pos = loop.find_tag(cif::as_string(v));
      if (key_pos < 0)  // missing keys are reported elsewhere
        return;
      key_positions.push_back(key_pos);
    }
    size_t dup_row = 0;
    int dup_counter = 0;
    const bool checked = key_positions.size() == 1
        ? check_dense_unique_key(loop, key_positions[0], dup_row, dup_counter)
        : check_integer_tuple_keys(loop, key_positions, dup_row, dup_counter);
    if (!checked) {
      std::unordered_set<std::string> seen_keys;
      for (size_t row_pos = 0; row_pos < loop.values.size(); row_pos += loop.width()) {
        std::string row_key;
        for (int k : key_positions) {
          row_key += cif::as_string(loop.values[row_pos + k]);
          row_key += '\1';
        }
        auto r = seen_keys.insert(row_key);
        if (!r.second) {
          dup_counter++;
          if (dup_row == 0)
            dup_row = row_pos;
        }
      }
    }
    if (dup_counter != 0) {
      warn(block, "category ", cat_name, " has ", dup_counter, " duplicated key",
           dup_counter == 1 ? ":\n  " : "s, first one:\n  ",
           gemmi::join_str(key_positions, " + ", [&](int k) {
             return gemmi::cat(loop.tags[k].substr(dot_pos+1), '=', loop.values[dup_row + k]);
           }));
    }
  }
}

namespace {

// Preserve row_as_string()'s distinction between null and empty text.
const char* row_key_part(const std::string& v, size_t* len) {
  static const char nul = '\0';
  if (cif::is_null(v)) {
    *len = 1;
    return &nul;
  }
  return value_bytes(v, len);
}

// Hash of a row; false if a value has '\v', the separator in row_as_string(),
// or cannot be decoded by row_key_part().
bool row_key_hash(const cif::Table::Row& row, size_t* h) {
  *h = 2166136261U;  // FNV-1a, with a separator that is not '\v'
  for (size_t k = 0; k != row.size(); ++k) {
    size_t len;
    const char* p = row_key_part(row[k], &len);
    if (p == nullptr)
      return false;
    for (size_t i = 0; i != len; ++i) {
      if (p[i] == '\v')
        return false;
      *h = (*h ^ (unsigned char) p[i]) * 16777619U;
    }
    *h = (*h ^ 0x100) * 16777619U;
  }
  *h ^= *h >> 15;  // FNV-1a mixes only upwards, the low bits are used here
  return true;
}

// Equal row_as_string() if no value has '\v' (rows checked by row_key_hash()).
bool same_row_key(const cif::Table::Row& a, const cif::Table::Row& b) {
  for (size_t k = 0; k != a.size(); ++k) {
    size_t len, len2;
    const char* p = row_key_part(a[k], &len);
    const char* p2 = row_key_part(b[k], &len2);
    if (!same_bytes(p, len, p2, len2))
      return false;
  }
  return true;
}

bool same_raw_values(const cif::Table::Row& a, const cif::Table::Row& b) {
  for (size_t k = 0; k != a.size(); ++k)
    if (!same_raw(a[k], b[k]))
      return false;
  return true;
}

constexpr size_t no_row = size_t(-1);

struct RowSlot {
  size_t hash;
  size_t row;
};

RowSlot& find_row_slot(std::vector<RowSlot>& slots, cif::Table& indexed,
                       const cif::Table::Row& row, size_t hash) {
  size_t mask = slots.size() - 1;
  for (size_t i = hash & mask; ; i = (i + 1) & mask) {
    RowSlot& slot = slots[i];
    if (slot.row == no_row ||
        (slot.hash == hash && same_row_key(row, indexed[slot.row])))
      return slot;
  }
}

bool grow_row_slots(std::vector<RowSlot>& slots) {
  if (slots.size() > slots.max_size() / 2)
    return false;
  std::vector<RowSlot> old(2 * slots.size(), RowSlot{0, no_row});
  old.swap(slots);
  size_t mask = slots.size() - 1;
  for (const RowSlot& slot : old)
    if (slot.row != no_row) {
      size_t i = slot.hash & mask;
      while (slots[i].row != no_row)
        i = (i + 1) & mask;
      slots[i] = slot;
    }
  return true;
}

// Index parent rows when they are the smaller or equal side.
bool count_missing_rows_forward(cif::Table& child_tab, cif::Table& parent_tab,
                                int& miss_counter, std::string& first_miss) {
  std::vector<RowSlot> slots(16, RowSlot{0, no_row});
  size_t distinct_count = 0;
  for (size_t i = 0; i != parent_tab.length(); ++i) {
    cif::Table::Row row = parent_tab[i];
    if (i != 0 && same_raw_values(row, parent_tab[i-1]))
      continue;
    size_t h;
    if (!row_key_hash(row, &h))
      return false;
    RowSlot& slot = find_row_slot(slots, parent_tab, row, h);
    if (slot.row != no_row)
      continue;
    slot = RowSlot{h, i};
    if (++distinct_count > slots.size() / 2 && !grow_row_slots(slots))
      return false;
  }
  int counter = 0;
  size_t first = no_row;
  bool missing = false;
  for (size_t i = 0; i != child_tab.length(); ++i) {
    cif::Table::Row row = child_tab[i];
    if (i == 0 || !same_raw_values(row, child_tab[i-1])) {
      missing = false;
      if (!std::all_of(row.begin(), row.end(), cif::is_null)) {
        size_t h;
        if (!row_key_hash(row, &h))
          return false;
        missing = find_row_slot(slots, parent_tab, row, h).row == no_row;
      }
    }
    if (missing && counter++ == 0)
      first = i;
  }
  miss_counter = counter;
  if (first != no_row)
    first_miss = gemmi::join_str(child_tab[first], '+');
  return true;
}

// Index the smaller side. A false result leaves the outputs untouched
// so the caller can retry with joined keys.
bool count_missing_rows(cif::Table& child_tab, cif::Table& parent_tab,
                        int& miss_counter, std::string& first_miss) {
  const size_t nrows = child_tab.length();
  if (nrows >= parent_tab.length())
    return count_missing_rows_forward(child_tab, parent_tab, miss_counter, first_miss);
  std::vector<RowSlot> slots(16, RowSlot{0, no_row});
  // Each child points to the first row with the same key. All-null rows
  // have no representative. Parent matches clear the representative's entry.
  std::vector<size_t> representative(nrows, no_row);
  size_t distinct_count = 0;
  for (size_t i = 0; i != nrows; ++i) {
    cif::Table::Row row = child_tab[i];
    if (std::all_of(row.begin(), row.end(), cif::is_null))
      continue;
    if (i != 0 && representative[i-1] != no_row && same_raw_values(row, child_tab[i-1])) {
      representative[i] = representative[i-1];
      continue;
    }
    size_t h;
    if (!row_key_hash(row, &h))
      return false;
    RowSlot& slot = find_row_slot(slots, child_tab, row, h);
    if (slot.row == no_row) {
      slot = RowSlot{h, i};
      representative[i] = i;
      if (++distinct_count > slots.size() / 2 && !grow_row_slots(slots))
        return false;
    } else {
      representative[i] = slot.row;
    }
  }
  for (size_t i = 0; i != parent_tab.length(); ++i) {
    cif::Table::Row row = parent_tab[i];
    if (i != 0 && same_raw_values(row, parent_tab[i-1]))
      continue;
    size_t h;
    if (!row_key_hash(row, &h))
      return false;
    const RowSlot& slot = find_row_slot(slots, child_tab, row, h);
    if (slot.row != no_row)
      representative[slot.row] = no_row;
  }
  for (size_t i = 0; i != nrows; ++i) {
    size_t first = representative[i];
    if (first != no_row && representative[first] != no_row && miss_counter++ == 0)
      first_miss = gemmi::join_str(child_tab[i], '+');
  }
  return true;
}

// Direct loop-row helpers to avoid Table::Row branching on large loops.
inline bool hash_cell(const std::string& v, size_t* out) {
  size_t len;
  const char* p = row_key_part(v, &len);
  if (p == nullptr)
    return false;
  size_t hv = 2166136261U;
  for (size_t i = 0; i != len; ++i) {
    if (p[i] == '\v')
      return false;
    hv = (hv ^ static_cast<unsigned char>(p[i])) * 16777619U;
  }
  *out = hv ^ (hv >> 15);
  return true;
}

inline size_t combine_col_hash(size_t h, size_t ch) {
  return (h * static_cast<size_t>(11400714819323198485ULL)) ^ ch;
}

bool row_key_hash_loop(const std::string* row, const int* cols, size_t ncols, size_t* h) {
  size_t hv = 0;
  for (size_t k = 0; k != ncols; ++k) {
    size_t ch;
    if (!hash_cell(row[cols[k]], &ch))
      return false;
    hv = combine_col_hash(hv, ch);
  }
  *h = hv ^ (hv >> 23);
  return true;
}

bool row_key_hash_table_cols(const cif::Table::Row& row, size_t* h) {
  size_t hv = 0;
  for (size_t k = 0; k != row.size(); ++k) {
    size_t ch;
    if (!hash_cell(row[k], &ch))
      return false;
    hv = combine_col_hash(hv, ch);
  }
  *h = hv ^ (hv >> 23);
  return true;
}

bool same_row_key_loop(const std::string* a, const int* acols,
                       const std::string* b, const int* bcols, size_t ncols) {
  for (size_t k = 0; k != ncols; ++k) {
    size_t len, len2;
    const char* p = row_key_part(a[acols[k]], &len);
    const char* p2 = row_key_part(b[bcols[k]], &len2);
    if (!same_bytes(p, len, p2, len2))
      return false;
  }
  return true;
}

bool same_raw_loop(const std::string* a, const std::string* b, const int* cols, size_t ncols) {
  for (size_t k = 0; k != ncols; ++k)
    if (!same_raw(a[cols[k]], b[cols[k]]))
      return false;
  return true;
}

bool all_null_loop(const std::string* row, const int* cols, size_t ncols) {
  for (size_t k = 0; k != ncols; ++k)
    if (!cif::is_null(row[cols[k]]))
      return false;
  return true;
}

bool has_lone_quote_loop(const std::string* row, const int* cols, size_t ncols) {
  for (size_t k = 0; k != ncols; ++k) {
    const std::string& v = row[cols[k]];
    if (v.size() == 1 && (v[0] == '"' || v[0] == '\''))
      return true;
  }
  return false;
}

constexpr uint32_t no_row32 = ~uint32_t(0);

struct CompactRowSlot {
  uint32_t hash;
  uint32_t row;
};

bool grow_compact_slots(std::vector<CompactRowSlot>& slots) {
  if (slots.size() > slots.max_size() / 2)
    return false;
  std::vector<CompactRowSlot> old(2 * slots.size(), CompactRowSlot{0, no_row32});
  old.swap(slots);
  size_t mask = slots.size() - 1;
  for (const CompactRowSlot& slot : old)
    if (slot.row != no_row32) {
      size_t i = slot.hash & mask;
      while (slots[i].row != no_row32)
        i = (i + 1) & mask;
      slots[i] = slot;
    }
  return true;
}

CompactRowSlot& find_compact_slot_table(std::vector<CompactRowSlot>& slots, cif::Table& indexed,
                                        const cif::Table::Row& row, uint32_t hash) {
  size_t mask = slots.size() - 1;
  for (size_t i = hash & mask; ; i = (i + 1) & mask) {
    CompactRowSlot& slot = slots[i];
    if (slot.row == no_row32 ||
        (slot.hash == hash && same_row_key(row, indexed[slot.row])))
      return slot;
  }
}

CompactRowSlot& find_row_slot_loop_table(std::vector<CompactRowSlot>& slots, cif::Table& indexed,
                                         const std::string* row, const int* row_cols,
                                         size_t ncols, uint32_t hash) {
  size_t mask = slots.size() - 1;
  if (indexed.loop_item) {
    const std::string* idx_data = indexed.loop_item->loop.values.data();
    const size_t idx_width = indexed.loop_item->loop.width();
    const int* idx_cols = indexed.positions.data();
    for (size_t i = hash & mask; ; i = (i + 1) & mask) {
      CompactRowSlot& slot = slots[i];
      if (slot.row == no_row32 ||
          (slot.hash == hash &&
           same_row_key_loop(row, row_cols, idx_data + size_t(slot.row) * idx_width, idx_cols, ncols)))
        return slot;
    }
  }
  for (size_t i = hash & mask; ; i = (i + 1) & mask) {
    CompactRowSlot& slot = slots[i];
    if (slot.row == no_row32)
      return slot;
    if (slot.hash == hash) {
      cif::Table::Row b = indexed[slot.row];
      bool eq = true;
      for (size_t k = 0; k != ncols; ++k) {
        size_t len, len2;
        const char* p = row_key_part(row[row_cols[k]], &len);
        const char* p2 = row_key_part(b[k], &len2);
        if (!same_bytes(p, len, p2, len2)) { eq = false; break; }
      }
      if (eq)
        return slot;
    }
  }
}

// Index the smaller table for batched parent/child checks.
// When rep != nullptr, skips all-null rows and fills representative[i].
bool index_small_table(cif::Table& tab, std::vector<CompactRowSlot>& slots,
                       std::vector<uint32_t>* rep, size_t& distinct_count) {
  const size_t nrows = tab.length();
  if (nrows >= no_row32)
    return false;
  distinct_count = 0;
  for (size_t i = 0; i != nrows; ++i) {
    cif::Table::Row row = tab[i];
    if (rep && std::all_of(row.begin(), row.end(), cif::is_null))
      continue;
    if (i != 0 && (!rep || (*rep)[i - 1] != no_row32) && same_raw_values(row, tab[i - 1])) {
      if (rep)
        (*rep)[i] = (*rep)[i - 1];
      continue;
    }
    size_t h64;
    if (!row_key_hash_table_cols(row, &h64))
      return false;
    uint32_t h = static_cast<uint32_t>(h64 ^ (h64 >> 32));
    CompactRowSlot& slot = find_compact_slot_table(slots, tab, row, h);
    if (slot.row == no_row32) {
      slot = CompactRowSlot{h, static_cast<uint32_t>(i)};
      if (rep)
        (*rep)[i] = static_cast<uint32_t>(i);
      if (++distinct_count > slots.size() / 2 && !grow_compact_slots(slots))
        return false;
    } else if (rep) {
      (*rep)[i] = slot.row;
    }
  }
  return true;
}

uint64_t update_row_hashes(const std::string* row, const std::string* prev,
                           const std::vector<int>& used_cols,
                           size_t col_hash[64], uint64_t& bad_mask, uint64_t* lone_mask) {
  uint64_t changed = 0;
  for (int c : used_cols) {
    if (prev && same_raw(row[c], prev[c]))
      continue;
    uint64_t bit = uint64_t(1) << c;
    changed |= bit;
    if (hash_cell(row[c], &col_hash[c])) {
      bad_mask &= ~bit;
      if (lone_mask)
        *lone_mask &= ~bit;
    } else {
      bad_mask |= bit;
      if (lone_mask) {
        const std::string& v = row[c];
        if (v.size() == 1 && (v[0] == '"' || v[0] == '\''))
          *lone_mask |= bit;
        else
          *lone_mask &= ~bit;
      }
    }
  }
  return changed;
}

bool logger_is_nonmutating(const Logger& logger) {
  if (!logger.callback || logger.threshold < 3)
    return true;
  using Fn = void(*)(const std::string&);
  if (const Fn* fn = logger.callback.target<Fn>())
    return *fn == &Logger::to_stdout || *fn == &Logger::to_stderr;
  return false;
}

} // anonymous namespace

void Ddl::check_parent_link(const ParentLink& link, const cif::Block& b) const {
  cif::Table child_tab = const_cast<cif::Block&>(b).find(link.child_tags);
  if (!child_tab.ok())
    return;
  cif::Table parent_tab = const_cast<cif::Block&>(b).find(link.parent_tags);
  if (!parent_tab.ok()) {
    warn(b, "missing ", tags_as_str(link.parent_tags),
         "\n  parent of ", tags_as_str(link.child_tags));
    return;
  }
  int miss_counter = 0;
  std::string first_miss;
  if (!count_missing_rows(child_tab, parent_tab, miss_counter, first_miss)) {
    std::unordered_set<std::string> parent_hashes;
    for (const cif::Table::Row row : parent_tab)
      parent_hashes.insert(row_as_string(row));
    for (const cif::Table::Row row : child_tab) {
      if (std::all_of(row.begin(), row.end(), cif::is_null))
        continue;
      if (parent_hashes.count(row_as_string(row)) == 0) {
        if (miss_counter == 0)
          first_miss = gemmi::join_str(row, '+');
        ++miss_counter;
      }
    }
  }
  if (miss_counter != 0)
    warn(b, miss_counter, " missing parent(s) in item-linked-group ", link.group,
         ":\n  child:  ", tags_as_str(link.child_tags),
         "\n  parent: ", tags_as_str(link.parent_tags),
         "\n  1st miss: ", first_miss);
}

void Ddl::check_parents(const cif::Block& b) const {
  cif::Block& mut_b = const_cast<cif::Block&>(b);
  const bool pure_logger = logger_is_nonmutating(logger);
  // Drop borrowed indexes before warnings when a custom logger may mutate the block.
  std::vector<std::pair<const std::string*, BorrowedValueSet>> parent_sets;
  parent_sets.reserve(32);
  size_t parent_sets_bytes = 0;
  constexpr size_t max_cached_slot_bytes = size_t(1) << 20;
  struct ScalarResult {
    bool computed = false;
    bool ok = false;
    int missing_counter = 0;
    std::string first_missing;
  };
  std::vector<ScalarResult> scalar_results;
  auto drop_scalar_state = [&] {
    parent_sets.clear();
    parent_sets_bytes = 0;
    scalar_results.clear();
  };
  auto maybe_drop_scalar_state = [&] {
    if (!pure_logger)
      drop_scalar_state();
  };
  std::unordered_set<std::string> present;
  for (const cif::Item& item : b.items) {
    if (item.type == cif::ItemType::Pair) {
      if (!cif::is_null(item.pair[1]))
        present.insert(item.pair[0]);
    } else if (item.type == cif::ItemType::Loop) {
      for (const std::string& tag : item.loop.tags)
        present.insert(tag);
    }
  }
  // Preserve exact unordered_set traversal order of present for _item_linked.
  struct ScalarItem {
    const std::string* child_tag;
    const std::string* parent_tag;
  };
  std::vector<ScalarItem> scalar_items;
  for (const std::string& child_tag : present) {
    auto it = item_parents_.find(child_tag);
    if (it != item_parents_.end())
      scalar_items.push_back(ScalarItem{&child_tag, &it->second});
  }

  auto find_cached_parent_idx = [&](const std::string& parent_tag) -> int {
    for (size_t k = 0; k != parent_sets.size(); ++k)
      if (*parent_sets[k].first == parent_tag)
        return static_cast<int>(k);
    return -1;
  };

  for (size_t si = 0; si != scalar_items.size(); ++si) {
    const std::string& child_tag = *scalar_items[si].child_tag;
    const std::string& parent_tag = *scalar_items[si].parent_tag;
    if (present.count(parent_tag) == 0) {
      maybe_drop_scalar_state();
      warn(b, "parent tag of ", child_tag, " is absent: ", parent_tag);
      continue;
    }

    int missing_counter = 0;
    std::string first_missing;
    bool ok = true;

    if (si < scalar_results.size() && scalar_results[si].computed) {
      ok = scalar_results[si].ok;
      missing_counter = scalar_results[si].missing_counter;
      first_missing = std::move(scalar_results[si].first_missing);
    } else {
      cif::Column parent_col = mut_b.find_values(parent_tag);
      cif::Column child_col = mut_b.find_values(child_tag);

      // If parent is a large loop and not cached, build all uncached parent
      // columns from the same loop in one linear pass.
      int cached_idx = find_cached_parent_idx(parent_tag);
      if (cached_idx < 0 && parent_col.item() && parent_col.item()->type == cif::ItemType::Loop &&
          parent_col.item()->loop.length() >= 1024 && parent_sets.size() < 32) {
        const cif::Item* ploop_item = parent_col.item();
        const cif::Loop& ploop = ploop_item->loop;
        struct PendingParent {
          const std::string* tag;
          size_t col;
          BorrowedValueSet set;
          const std::string* prev = nullptr;
          bool ok = true;
        };
        std::vector<PendingParent> pending;
        for (size_t j = si; j != scalar_items.size() && parent_sets.size() + pending.size() < 32; ++j) {
          const std::string* ptag = scalar_items[j].parent_tag;
          if (present.count(*ptag) == 0 || find_cached_parent_idx(*ptag) >= 0)
            continue;
          bool dup = false;
          for (const auto& pp : pending)
            if (*pp.tag == *ptag) { dup = true; break; }
          if (dup)
            continue;
          cif::Column pc = mut_b.find_values(*ptag);
          if (pc.item() == ploop_item)
            pending.push_back(PendingParent{ptag, pc.col(), BorrowedValueSet{}, nullptr, true});
        }
        if (pending.size() >= 2) {
          const std::string* pdata = ploop.values.data();
          const size_t pwidth = ploop.width();
          const size_t nvals = ploop.values.size();
          size_t active_p = pending.size();
          for (size_t row = 0; row < nvals && active_p != 0; row += pwidth) {
            for (PendingParent& pp : pending) {
              if (!pp.ok)
                continue;
              const std::string& val = pdata[row + pp.col];
              if (!cif::is_null(val) && !(pp.prev && same_raw(*pp.prev, val))) {
                size_t len;
                const char* p = value_bytes(val, &len);
                if (p == nullptr || !pp.set.insert(val, p, len) ||
                    pp.set.slot_bytes() > max_cached_slot_bytes) {
                  pp.ok = false;
                  --active_p;
                }
              }
              pp.prev = &val;
            }
          }
          for (PendingParent& pp : pending) {
            if (pp.ok && parent_sets.size() < 32 &&
                pp.set.slot_bytes() <= max_cached_slot_bytes - parent_sets_bytes) {
              parent_sets_bytes += pp.set.slot_bytes();
              parent_sets.emplace_back(pp.tag, std::move(pp.set));
            }
          }
          cached_idx = find_cached_parent_idx(parent_tag);
        }
      }

      // If child is a large loop, batch all remaining scalar checks on the same
      // child loop in one linear pass.
      bool batched = false;
      if (child_col.item() && child_col.item()->type == cif::ItemType::Loop &&
          child_col.item()->loop.length() >= 1024) {
        const cif::Item* cloop_item = child_col.item();
        const cif::Loop& cloop = cloop_item->loop;
        struct PendingChild {
          size_t idx;
          size_t col;
          int cached_pidx = -1;
          BorrowedValueSet owned_set;
          const std::string* prev = nullptr;
          const std::string* first = nullptr;
          int missing_counter = 0;
          bool missing = false;
          bool ok = true;
        };
        std::vector<PendingChild> batch;
        for (size_t j = si; j != scalar_items.size(); ++j) {
          if (j < scalar_results.size() && scalar_results[j].computed)
            continue;
          const std::string* ctag = scalar_items[j].child_tag;
          const std::string* ptag = scalar_items[j].parent_tag;
          if (present.count(*ptag) == 0)
            continue;
          cif::Column cc = mut_b.find_values(*ctag);
          if (cc.item() != cloop_item)
            continue;
          batch.emplace_back();
          PendingChild& pc = batch.back();
          pc.idx = j;
          pc.col = cc.col();
          pc.cached_pidx = find_cached_parent_idx(*ptag);
          if (pc.cached_pidx < 0) {
            pc.ok = add_parent_values(mut_b.find_values(*ptag), pc.owned_set);
            if (pc.ok && parent_sets.size() < 32 &&
                pc.owned_set.slot_bytes() <= max_cached_slot_bytes - parent_sets_bytes) {
              parent_sets_bytes += pc.owned_set.slot_bytes();
              pc.cached_pidx = static_cast<int>(parent_sets.size());
              parent_sets.emplace_back(ptag, std::move(pc.owned_set));
            }
          }
        }
        if (batch.size() >= 2) {
          batched = true;
          const std::string* cdata = cloop.values.data();
          const size_t cwidth = cloop.width();
          const size_t nvals = cloop.values.size();
          for (size_t row = 0; row < nvals; row += cwidth) {
            for (PendingChild& pc : batch) {
              if (!pc.ok)
                continue;
              const std::string& val = cdata[row + pc.col];
              if (!(pc.prev && same_raw(*pc.prev, val))) {
                pc.missing = false;
                if (!cif::is_null(val)) {
                  size_t len;
                  const char* p = value_bytes(val, &len);
                  if (p == nullptr) {
                    pc.ok = false;
                    continue;
                  }
                  BorrowedValueSet& pset = pc.cached_pidx >= 0
                      ? parent_sets[pc.cached_pidx].second : pc.owned_set;
                  pc.missing = !pset.contains(p, len);
                }
              }
              pc.prev = &val;
              if (pc.missing && pc.missing_counter++ == 0)
                pc.first = &val;
            }
          }
          if (scalar_results.size() < scalar_items.size())
            scalar_results.resize(scalar_items.size());
          for (PendingChild& pc : batch) {
            ScalarResult& res = scalar_results[pc.idx];
            res.computed = true;
            res.ok = pc.ok;
            res.missing_counter = pc.ok ? pc.missing_counter : 0;
            if (pc.ok && pc.first)
              res.first_missing = cif::as_string(*pc.first);
          }
          ok = scalar_results[si].ok;
          missing_counter = scalar_results[si].missing_counter;
          first_missing = std::move(scalar_results[si].first_missing);
        }
      }

      if (!batched) {
        BorrowedValueSet new_set;
        BorrowedValueSet* parent_set = cached_idx >= 0 ? &parent_sets[cached_idx].second : nullptr;
        if (!parent_set) {
          parent_set = &new_set;
          ok = add_parent_values(parent_col, new_set);
        }
        ok = ok && count_missing_values(*parent_set, child_col, missing_counter, first_missing);
        if (ok && missing_counter == 0 && parent_set == &new_set && parent_sets.size() < 32 &&
            new_set.slot_bytes() <= max_cached_slot_bytes - parent_sets_bytes) {
          parent_sets_bytes += new_set.slot_bytes();
          parent_sets.emplace_back(&parent_tag, std::move(new_set));
        }
      }
    }

    if (!ok) {
      drop_scalar_state();
      std::unordered_set<std::string> parent_hashes;
      for (const std::string& parent : mut_b.find_values(parent_tag))
        if (!cif::is_null(parent))
          parent_hashes.insert(cif::as_string(parent));
      for (const std::string& child : mut_b.find_values(child_tag))
        if (!cif::is_null(child) && parent_hashes.count(cif::as_string(child)) == 0)
          if (missing_counter++ == 0)
            first_missing = cif::as_string(child);
    }
    if (missing_counter != 0) {
      maybe_drop_scalar_state();
      warn(b, missing_counter, " missing parent(s) of ", child_tag,
           " in ", parent_tag, ", first one: ", first_missing);
    }
  }
  drop_scalar_state();

  // Grouped parent links (_pdbx_item_linked_group_list), in exact dictionary order.
  struct LinkResult {
    bool computed = false;
    bool ok = false;
    int miss_counter = 0;
    std::string first_miss;
  };
  std::vector<LinkResult> link_results;
  constexpr size_t max_batch_index_bytes = size_t(4) << 20;

  auto report_link = [&](const ParentLink& link, bool ok, int miss_counter,
                         std::string first_miss) {
    if (!ok) {
      if (!pure_logger)
        link_results.clear();
      check_parent_link(link, b);
      return;
    }
    if (miss_counter != 0) {
      if (!pure_logger)
        link_results.clear();
      warn(b, miss_counter, " missing parent(s) in item-linked-group ", link.group,
           ":\n  child:  ", tags_as_str(link.child_tags),
           "\n  parent: ", tags_as_str(link.parent_tags),
           "\n  1st miss: ", first_miss);
    }
  };

  for (size_t idx = 0; idx != parents_.size(); ++idx) {
    const ParentLink& link = parents_[idx];
    if (present.find(link.child_tags[0]) == present.end())
      continue;
    if (idx < link_results.size() && link_results[idx].computed) {
      report_link(link, link_results[idx].ok, link_results[idx].miss_counter,
                  std::move(link_results[idx].first_miss));
      continue;
    }
    cif::Table child_tab = mut_b.find(link.child_tags);
    if (!child_tab.ok())
      continue;
    cif::Table parent_tab = mut_b.find(link.parent_tags);
    if (!parent_tab.ok()) {
      if (!pure_logger)
        link_results.clear();
      warn(b, "missing ", tags_as_str(link.parent_tags),
           "\n  parent of ", tags_as_str(link.child_tags));
      continue;
    }

    // Reverse batch: child_len < parent_len, parent is a loop.
    if (parent_tab.loop_item && child_tab.length() < parent_tab.length() &&
        parent_tab.length() >= 1024) {
      const cif::Item* ploop_item = parent_tab.loop_item;
      const cif::Loop& ploop = ploop_item->loop;
      const size_t pnrows = ploop.length();
      const size_t pwidth = ploop.width();

      struct RevLink {
        size_t link_idx;
        cif::Table child_tab;
        std::vector<int> parent_cols;
        std::vector<CompactRowSlot> slots;
        std::vector<uint32_t> representative;
        std::vector<uint64_t> bloom;
        uint32_t bloom_mask = 0;
        size_t remaining = 0;
        bool ok = true;
      };
      struct ParentGroup {
        std::vector<int> cols;
        uint64_t col_mask = 0;
        std::vector<size_t> link_indices;
        size_t active_links = 0;
        bool failed = false;
      };

      std::vector<RevLink> rev_links;
      std::vector<ParentGroup> groups;
      size_t index_bytes = 0;

      for (size_t j = idx; j != parents_.size(); ++j) {
        if (j < link_results.size() && link_results[j].computed)
          continue;
        if (present.find(parents_[j].child_tags[0]) == present.end())
          continue;
        cif::Table ct = (j == idx) ? child_tab : mut_b.find(parents_[j].child_tags);
        if (!ct.ok())
          continue;
        cif::Table pt = (j == idx) ? parent_tab : mut_b.find(parents_[j].parent_tags);
        if (!pt.ok() || pt.loop_item != ploop_item || ct.length() >= pnrows)
          continue;
        const size_t cnrows = ct.length();
        size_t est_bytes = cnrows * sizeof(uint32_t) + cnrows * 2 * sizeof(CompactRowSlot);
        if (!rev_links.empty() && index_bytes + est_bytes > max_batch_index_bytes)
          continue;

        rev_links.push_back(RevLink{j, ct, pt.positions,
                                    std::vector<CompactRowSlot>(16, CompactRowSlot{0, no_row32}),
                                    std::vector<uint32_t>(cnrows, no_row32), {}, 0, 0, true});
        RevLink& rl = rev_links.back();
        size_t distinct_count = 0;
        rl.ok = index_small_table(ct, rl.slots, &rl.representative, distinct_count);
        rl.remaining = distinct_count;
        if (rl.ok && distinct_count != 0) {
          size_t bbits = 64;
          while (bbits < distinct_count * 8 && bbits < (size_t(1) << 21))
            bbits <<= 1;
          rl.bloom_mask = static_cast<uint32_t>(bbits - 1);
          rl.bloom.assign(bbits >> 6, 0);
          for (const CompactRowSlot& s : rl.slots) {
            if (s.row != no_row32) {
              uint32_t b1 = s.hash & rl.bloom_mask;
              uint32_t b2 = ((s.hash >> 16) ^ (s.hash * 2654435761U >> 11)) & rl.bloom_mask;
              rl.bloom[b1 >> 6] |= uint64_t(1) << (b1 & 63);
              rl.bloom[b2 >> 6] |= uint64_t(1) << (b2 & 63);
            }
          }
        }
        index_bytes += rl.slots.capacity() * sizeof(CompactRowSlot) +
                       rl.representative.capacity() * sizeof(uint32_t) +
                       rl.bloom.capacity() * sizeof(uint64_t);
        if (rl.ok) {
          size_t gidx = groups.size();
          for (size_t g = 0; g != groups.size(); ++g)
            if (groups[g].cols == rl.parent_cols) { gidx = g; break; }
          if (gidx == groups.size()) {
            groups.push_back(ParentGroup{rl.parent_cols, 0, {}, 0, false});
            if (pwidth <= 64)
              for (int c : rl.parent_cols)
                groups.back().col_mask |= uint64_t(1) << c;
          }
          groups[gidx].link_indices.push_back(rev_links.size() - 1);
          if (rl.remaining != 0)
            ++groups[gidx].active_links;
        }
      }

      if (!groups.empty()) {
        std::vector<int> used_cols;
        if (pwidth <= 64) {
          uint64_t all_mask = 0;
          for (const auto& g : groups)
            all_mask |= g.col_mask;
          for (size_t c = 0; c != pwidth; ++c)
            if (all_mask & (uint64_t(1) << c))
              used_cols.push_back(static_cast<int>(c));
        }

        size_t col_hash[64] = {};
        uint64_t bad_mask = 0;
        uint64_t lone_mask = 0;
        const std::string* pdata = ploop.values.data();
        for (size_t i = 0; i != pnrows; ++i) {
          const std::string* row = pdata + i * pwidth;
          uint64_t changed = pwidth <= 64
              ? update_row_hashes(row, i ? row - pwidth : nullptr, used_cols,
                                  col_hash, bad_mask, &lone_mask)
              : ~uint64_t(0);
          for (ParentGroup& g : groups) {
            if (g.failed)
              continue;
            const int* gcols = g.cols.data();
            const size_t ncols = g.cols.size();
            if (i != 0) {
              if (pwidth <= 64) {
                if ((changed & g.col_mask) == 0)
                  continue;
              } else if (same_raw_loop(row, row - pwidth, gcols, ncols)) {
                continue;
              }
            }
            if (g.active_links == 0) {
              // All child keys already matched; only a lone quote could throw in fallback.
              bool lq = (pwidth <= 64) ? ((lone_mask & g.col_mask) != 0)
                                       : has_lone_quote_loop(row, gcols, ncols);
              if (lq) {
                g.failed = true;
                for (size_t li : g.link_indices)
                  rev_links[li].ok = false;
              }
              continue;
            }
            size_t h = 0;
            if (pwidth <= 64) {
              if ((bad_mask & g.col_mask) != 0) {
                g.failed = true;
                g.active_links = 0;
                for (size_t li : g.link_indices)
                  rev_links[li].ok = false;
                continue;
              }
              for (size_t k = 0; k != ncols; ++k)
                h = combine_col_hash(h, col_hash[gcols[k]]);
              h ^= h >> 23;
            } else if (!row_key_hash_loop(row, gcols, ncols, &h)) {
              g.failed = true;
              g.active_links = 0;
              for (size_t li : g.link_indices)
                rev_links[li].ok = false;
              continue;
            }
            uint32_t h32 = static_cast<uint32_t>(h ^ (h >> 32));
            uint32_t h32_b2 = (h32 >> 16) ^ (h32 * 2654435761U >> 11);
            for (size_t li : g.link_indices) {
              RevLink& rl = rev_links[li];
              if (rl.remaining == 0)
                continue;
              uint32_t b1 = h32 & rl.bloom_mask;
              if (((rl.bloom[b1 >> 6] >> (b1 & 63)) & 1) == 0)
                continue;
              uint32_t b2 = h32_b2 & rl.bloom_mask;
              if (((rl.bloom[b2 >> 6] >> (b2 & 63)) & 1) == 0)
                continue;
              const CompactRowSlot& slot = find_row_slot_loop_table(rl.slots, rl.child_tab,
                                                                    row, gcols, ncols, h32);
              if (slot.row != no_row32 && rl.representative[slot.row] != no_row32) {
                rl.representative[slot.row] = no_row32;
                if (--rl.remaining == 0)
                  --g.active_links;
              }
            }
          }
        }
      }

      if (link_results.size() < parents_.size())
        link_results.resize(parents_.size());
      for (RevLink& rl : rev_links) {
        LinkResult& res = link_results[rl.link_idx];
        res.computed = true;
        res.ok = rl.ok;
        res.miss_counter = 0;
        res.first_miss.clear();
        if (rl.ok && rl.remaining != 0) {
          const size_t cnrows = rl.representative.size();
          for (size_t i = 0; i != cnrows; ++i) {
            uint32_t first = rl.representative[i];
            if (first != no_row32 && rl.representative[first] != no_row32 && res.miss_counter++ == 0)
              res.first_miss = gemmi::join_str(rl.child_tab[i], '+');
          }
        }
      }
      report_link(link, link_results[idx].ok, link_results[idx].miss_counter,
                  link_results[idx].first_miss);
      continue;
    }

    // Forward batch: child_len >= parent_len, child is a loop.
    if (child_tab.loop_item && child_tab.length() >= parent_tab.length() &&
        child_tab.length() >= 1024) {
      const cif::Item* cloop_item = child_tab.loop_item;
      const cif::Loop& cloop = cloop_item->loop;
      const size_t cnrows = cloop.length();
      const size_t cwidth = cloop.width();

      struct FwdLink {
        size_t link_idx;
        cif::Table child_tab;
        cif::Table parent_tab;
        std::vector<int> child_cols;
        uint64_t col_mask = 0;
        std::vector<CompactRowSlot> slots;
        int miss_counter = 0;
        size_t first = no_row;
        bool missing = false;
        bool ok = true;
      };

      std::vector<FwdLink> fwd_links;
      size_t index_bytes = 0;
      uint64_t all_mask = 0;

      for (size_t j = idx; j != parents_.size(); ++j) {
        if (j < link_results.size() && link_results[j].computed)
          continue;
        if (present.find(parents_[j].child_tags[0]) == present.end())
          continue;
        cif::Table ct = (j == idx) ? child_tab : mut_b.find(parents_[j].child_tags);
        if (!ct.ok() || ct.loop_item != cloop_item)
          continue;
        cif::Table pt = (j == idx) ? parent_tab : mut_b.find(parents_[j].parent_tags);
        if (!pt.ok() || cnrows < pt.length())
          continue;
        const size_t pnrows = pt.length();
        size_t est_bytes = pnrows * 2 * sizeof(CompactRowSlot);
        if (!fwd_links.empty() && index_bytes + est_bytes > max_batch_index_bytes)
          continue;

        fwd_links.push_back(FwdLink{j, ct, pt, ct.positions, 0,
                                    std::vector<CompactRowSlot>(16, CompactRowSlot{0, no_row32}),
                                    0, no_row, false, true});
        FwdLink& fl = fwd_links.back();
        size_t distinct_count = 0;
        fl.ok = index_small_table(pt, fl.slots, nullptr, distinct_count);
        index_bytes += fl.slots.capacity() * sizeof(CompactRowSlot);
        if (fl.ok && cwidth <= 64) {
          for (int c : fl.child_cols)
            fl.col_mask |= uint64_t(1) << c;
          all_mask |= fl.col_mask;
        }
      }

      std::vector<int> used_cols;
      if (cwidth <= 64) {
        for (size_t c = 0; c != cwidth; ++c)
          if (all_mask & (uint64_t(1) << c))
            used_cols.push_back(static_cast<int>(c));
      }

      size_t col_hash[64] = {};
      uint64_t bad_mask = 0;
      const std::string* cdata = cloop.values.data();
      for (size_t i = 0; i != cnrows; ++i) {
        const std::string* row = cdata + i * cwidth;
        uint64_t changed = cwidth <= 64
            ? update_row_hashes(row, i ? row - cwidth : nullptr, used_cols,
                                col_hash, bad_mask, nullptr)
            : ~uint64_t(0);
        for (FwdLink& fl : fwd_links) {
          if (!fl.ok)
            continue;
          const int* ccols = fl.child_cols.data();
          const size_t ncols = fl.child_cols.size();
          bool need_check = (i == 0);
          if (!need_check) {
            if (cwidth <= 64)
              need_check = (changed & fl.col_mask) != 0;
            else
              need_check = !same_raw_loop(row, row - cwidth, ccols, ncols);
          }
          if (need_check) {
            fl.missing = false;
            if (!all_null_loop(row, ccols, ncols)) {
              size_t h = 0;
              if (cwidth <= 64) {
                if ((bad_mask & fl.col_mask) != 0) {
                  fl.ok = false;
                  continue;
                }
                for (size_t k = 0; k != ncols; ++k)
                  h = combine_col_hash(h, col_hash[ccols[k]]);
                h ^= h >> 23;
              } else if (!row_key_hash_loop(row, ccols, ncols, &h)) {
                fl.ok = false;
                continue;
              }
              uint32_t h32 = static_cast<uint32_t>(h ^ (h >> 32));
              fl.missing = find_row_slot_loop_table(fl.slots, fl.parent_tab,
                                                    row, ccols, ncols, h32).row == no_row32;
            }
          }
          if (fl.missing && fl.miss_counter++ == 0)
            fl.first = i;
        }
      }

      if (link_results.size() < parents_.size())
        link_results.resize(parents_.size());
      for (FwdLink& fl : fwd_links) {
        LinkResult& res = link_results[fl.link_idx];
        res.computed = true;
        res.ok = fl.ok;
        res.miss_counter = fl.ok ? fl.miss_counter : 0;
        res.first_miss.clear();
        if (fl.ok && fl.first != no_row)
          res.first_miss = gemmi::join_str(fl.child_tab[fl.first], '+');
      }
      report_link(link, link_results[idx].ok, link_results[idx].miss_counter,
                  link_results[idx].first_miss);
      continue;
    }

    int miss_counter = 0;
    std::string first_miss;
    bool ok = count_missing_rows(child_tab, parent_tab, miss_counter, first_miss);
    report_link(link, ok, miss_counter, first_miss);
  }
}

void Ddl::read_ddl1_block(cif::Block& block) {
  for (std::string& name : block.find_values("_name"))
    name_index_.emplace(to_lower(cif::as_string(name)), &block);
  if (block.name == "on_this_dictionary") {
    const std::string* dic_name = block.find_value("_dictionary_name");
    if (dic_name)
      dict_name = cif::as_string(*dic_name);
    const std::string* dic_ver = block.find_value("_dictionary_version");
    if (dic_ver)
      dict_version = cif::as_string(*dic_ver);
  }
}

void Ddl::read_ddl2_block(cif::Block& block) {
  for (cif::Item& item : block.items) {
    if (item.type == cif::ItemType::Frame) {
      for (const char* tag : {"_item.name", "_category.id"}) {
        if (cif::Column col = item.frame.find_values(tag)) {
          for (const std::string& name : col)
            name_index_.emplace(to_lower(cif::as_string(name)), &item.frame);
          break;
        }
      }
    } else if (item.type == cif::ItemType::Pair) {
      if (item.pair[0] == "_dictionary.title")
        dict_name = item.pair[1];
      else if (item.pair[0] == "_dictionary.version")
        dict_version = item.pair[1];
    }
  }

  if (use_regex)
    for (auto row : block.find("_item_type_list.", {"code", "construct"})) {
      try {
        std::string re_str = row.str(1);
        // mmcif_pdbx_v50.dic uses custom flavour of regex:
        // character classes have unescaped \, but recognize \n, \t, etc.
        // Here is a quick fix:
        gemmi::replace_all(re_str, "/\\{}", "/\\\\{}");
        // in binary, \<newline> is apparently meant to be ignored
        gemmi::replace_all(re_str, "\\\n", "");
        gemmi::replace_all(re_str, "\\\r\n", "");
        auto flag = std::regex::awk | std::regex::optimize;
        std::string code = row.str(0);
        auto inserted = regexes_.emplace(code, std::regex(re_str, flag));
        if (inserted.second) {
          CharSetMatcher matcher;
          if (parse_fast_charset(re_str, matcher.bits, matcher.allow_empty))
            fast_regexes_.emplace(code, matcher);
        }
      } catch (const std::regex_error& e) {
        logger.mesg("Bad DDL2: can't parse regex for '", row[0], "': ", e.what());
        // add an always-matching placeholder to avoid errors later
        regexes_.emplace(row.str(0), std::regex(".*"));
      }
    }

  if (use_parents) {
    // read child-parent relations from _pdbx_item_linked_group_list
    cif::Table tab = block.find("_pdbx_item_linked_group_list.",
                                {"child_category_id", "link_group_id",
                                 "child_name", "parent_name"});
    ParentLink* it = nullptr;
    for (cif::Table::Row row : tab) {
      std::string group = row.str(0);
      group += ' ';
      group += row[1];
      // here we assume the table is ordered
      if (!it || group != it->group) {
        parents_.emplace_back();
        it = &parents_.back();
        it->group = group;
      }
      it->child_tags.push_back(row.str(2));
      it->parent_tags.push_back(row.str(3));
    }

    // sanity check
    for (ParentLink& link : parents_) {
      bool ok = true;
      if (common_category(link.child_tags) == 0) {
        logger.mesg("Bad DDL2: linked group [", link.group,
                    "] has children in different categories");
        ok = false;
      }
      if (common_category(link.parent_tags) == 0) {
        logger.mesg("Bad DDL2: linked group [", link.group,
                    "] has parents in different categories");
        ok = false;
      }
      if (!ok) {
        // the simplest fix: leave only the first relation
        link.child_tags.resize(1);
        link.parent_tags.resize(1);
      }
    }
  }

  if (use_parents)
    // check child-parent relations from _item_linked
    for (cif::Item& item : block.items) {
      if (item.type == cif::ItemType::Frame &&
          item.frame.has_tag("_item_linked.child_name"))
        for (auto row : item.frame.find("_item_linked.", {"child_name", "parent_name"})) {
          std::string child_name = row.str(0);
          std::string parent_name = row.str(1);
          auto it = item_parents_.find(child_name);
          if (it == item_parents_.end())
            item_parents_.emplace(child_name, parent_name);
          else if (it->second != parent_name)
            logger.mesg("Bad DDL2: different parents for ", child_name, ": ",
                        it->second, " and ", parent_name);
        }
    }
}

static const char* wrong_ddl2_context(const cif::Block& dict_block) {
  const std::string* context = dict_block.find_value("_pdbx_item_context.type");
  if (context && *context == "WWPDB_LOCAL")
    return " is for pdb internal use";
  if (context && *context == "WWPDB_DEPRECATED")
    return " is deprecated";
  return nullptr;
}

bool Ddl::validate_cif(const cif::Document& doc) const {
  bool ok = true;
  for (const cif::Block& b : doc.blocks)
    if (!validate_block(b, doc.source))
      ok = false;
  return ok;
}

bool Ddl::validate_block(const cif::Block& b, const std::string& source) const {
  bool ok = true;
  std::string msg;
  auto err = [&](const cif::Item& item, const std::string& s) {
    ok = false;
    logger.level<3>(source, ':', item.line_number, " [", b.name, "] ", s);
  };
  auto find_fast = [](const Ddl* self, const std::string& code, bool& allow_empty) -> const uint64_t* {
    auto it = self->fast_regexes_.find(code);
    if (it == self->fast_regexes_.end())
      return nullptr;
    allow_empty = it->second.allow_empty;
    return it->second.bits;
  };
  for (const cif::Item& item : b.items) {
    if (item.type == cif::ItemType::Pair) {
      const std::string& tag = item.pair[0];
      cif::Block* dict_block = find_rules(tag);
      if (!dict_block) {
        if (print_unknown_tags)
          warn(b, "unknown tag ", tag);
        continue;
      }
      // validate pair
      if (major_version == 1) {
        Ddl1Rules rules(*dict_block);
        if (rules.is_list() == Trinary::Yes)
          err(item, tag + " must be a list");
        if (!rules.validate_value(item.pair[1], &msg))
          err(item, msg);
      } else {
        if (use_context)
          if (const char* bad_ctx = wrong_ddl2_context(*dict_block))
            err(item, tag + bad_ctx);
        Ddl2Rules rules(*dict_block, this, tag, find_fast);
        if (!rules.validate_value(item.pair[1], msg))
          err(item, msg);
      }
    } else if (item.type == cif::ItemType::Loop) {
      const size_t ncol = item.loop.tags.size();
      if (major_version == 1) {
        for (size_t i = 0; i != ncol; i++) {
          const std::string& tag = item.loop.tags[i];
          cif::Block* dict_block = find_rules(tag);
          if (!dict_block) {
            if (print_unknown_tags)
              warn(b, "unknown tag ", tag);
            continue;
          }
          Ddl1Rules rules(*dict_block);
          if (rules.is_list() == Trinary::No)
            err(item, tag + " in list");
          for (size_t j = i; j < item.loop.values.size(); j += ncol)
            if (!rules.validate_value(item.loop.values[j], &msg)) {
              err(item, cat(tag, ": ", msg));
              break; // stop after first error to avoid clutter
            }
        }
      } else {
        enum class ColKind : char { SimpleCharset, SimpleFloat, General };
        struct ActiveCol {
          size_t index;
          ColKind kind;
          Ddl2Rules rules;
          const std::string* last_valid = nullptr;
          bool failed = false;
          bool lone_quote = false;
          std::string err_msg;
        };
        std::vector<ActiveCol> active;
        active.reserve(ncol);
        for (size_t col = 0; col < ncol; ) {
          active.clear();
          size_t run_end = col;
          for (; run_end != ncol; ++run_end) {
            const std::string& tag = item.loop.tags[run_end];
            cif::Block* dict_block = find_rules(tag);
            if (!dict_block) {
              if (run_end == col) {
                if (print_unknown_tags)
                  warn(b, "unknown tag ", tag);
                ++run_end;
              }
              break;
            }
            if (use_context) {
              if (const char* bad_ctx = wrong_ddl2_context(*dict_block)) {
                if (run_end != col)
                  break;
                err(item, tag + bad_ctx);
              }
            }
            Ddl2Rules rules(*dict_block, this, tag, find_fast, run_end != col);
            if (rules.has_undef_type() && run_end != col)
              break;
            if (!rules.is_noop()) {
              ColKind kind = rules.is_simple_charset() ? ColKind::SimpleCharset
                           : rules.is_simple_float()   ? ColKind::SimpleFloat
                                                       : ColKind::General;
              active.push_back(ActiveCol{run_end, kind, std::move(rules)});
            }
          }
          if (!active.empty()) {
            const size_t nvals = item.loop.values.size();
            const std::string* vals = item.loop.values.data();
            size_t remaining_active = active.size();
            for (size_t row = 0; row < nvals && remaining_active != 0; row += ncol) {
              for (ActiveCol& c : active) {
                if (c.failed)
                  continue;
                const std::string& val = vals[row + c.index];
                if (c.kind == ColKind::SimpleCharset) {
                  int r = c.rules.check_simple_charset(val);
                  if (r <= 0) {
                    c.failed = true;
                    --remaining_active;
                    if (r < 0)
                      c.lone_quote = true;
                    else
                      c.err_msg = c.rules.regex_error_msg(val);
                  }
                } else if (c.kind == ColKind::SimpleFloat) {
                  if (!c.rules.check_simple_float(val)) {
                    c.failed = true;
                    --remaining_active;
                    c.err_msg = c.rules.float_error_msg(val);
                  }
                } else {
                  if (!c.last_valid || !same_raw(val, *c.last_valid)) {
                    try {
                      if (!c.rules.validate_value(val, c.err_msg)) {
                        c.failed = true;
                        --remaining_active;
                      } else {
                        c.last_valid = &val;
                      }
                    } catch (const std::length_error&) {
                      c.failed = true;
                      c.lone_quote = true;
                      --remaining_active;
                    }
                  }
                }
              }
            }
            bool emitted = false;
            for (const ActiveCol& c : active) {
              if (!c.failed)
                continue;
              if (c.lone_quote)
                (void) cif::as_string("\"");  // throws std::length_error in exact column order
              err(item, cat(item.loop.tags[c.index], ": ", c.err_msg));
              // A logger callback may have mutated subsequent columns; re-run from c.index + 1.
              col = c.index + 1;
              emitted = true;
              break;
            }
            if (emitted)
              continue;
          }
          col = run_end;
        }
      }
    } else if (item.type == cif::ItemType::Frame) {
      validate_block(item.frame, source);
    }
  }

  if (major_version == 2) {
    if (use_mandatory)
      check_mandatory_items(b);
    if (use_unique_keys) {
      for (const cif::Item& item : b.items)
        if (item.type == cif::ItemType::Loop)
          check_unique_keys_in_loop(item.loop, b);
    }
    if (use_parents)
      check_parents(b);
  }

  return ok;
}

void Ddl::read_ddl(cif::Document&& doc) {
  ddl_docs_.emplace_back(new cif::Document(std::move(doc)));
  cif::Document& ddl_doc = *ddl_docs_.back();
  // perhaps we should check the content instead
  if (major_version == 0)
    major_version = (ddl_doc.blocks.size() > 1 ? 1 : 2);

  for (cif::Block& b : ddl_doc.blocks)
    if (major_version == 1)
      read_ddl1_block(b);
    else
      read_ddl2_block(b);
}

}} // namespace gemmi::cif
