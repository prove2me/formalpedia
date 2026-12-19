-- Prove2me | Theorems.hex_b7.hex_b4.Thm_JwsCompact_compact_of_parse
-- name    : JwsCompact.compact_of_parse
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:19:11.996092+00:00
-- url     : https://prove2.me/theorems/b7b47bc2-c97d-55c6-ba14-2d57161760d9
-- title:
--   A string that parses is the compact serialization of its parts
-- statement:
--   For every string $t$ and byte lists $h,p,s$, if `parse t = some (h, p, s)` then `compact h p s = t`. Whatever string the parser accepts is exactly the compact serialization of the three octet strings it returns, so the parser accepts no second representation of the same header, payload and signature (no extra padding, no nonzero pad bits, no third period, no non-alphabet characters). Source: RFC 7515 §7.1 with RFC 4648 §3.3, §3.5.
-- source:
--   RFC 7515 section 7.1 (https://www.rfc-editor.org/rfc/rfc7515.html#section-7.1) with RFC 4648 sections 3.3 and 3.5

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- If a string parses, it is the compact serialization of the parsed parts: no other string is accepted for them. -/
theorem compact_of_parse (t : List Char) (h p s : List Byte) (e : parse t = some (h, p, s)) :
    compact h p s = t := by sorry

end JwsCompact
