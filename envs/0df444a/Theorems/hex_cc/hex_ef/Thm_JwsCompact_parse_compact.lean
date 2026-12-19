-- Prove2me | Theorems.hex_cc.hex_ef.Thm_JwsCompact_parse_compact
-- name    : JwsCompact.parse_compact
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:17:54.656091+00:00
-- url     : https://prove2.me/theorems/ccef3ebc-542c-50f3-ae36-8ba815e3ebdd
-- title:
--   Parsing a compact serialization returns its header, payload and signature
-- statement:
--   For all byte lists $h,p,s$, parsing the compact serialization `encode h ++ "." ++ encode p ++ "." ++ encode s` returns `some (h, p, s)`. This includes empty parts (for example `compact [] [] []` is `..` and parses to three empty lists). Source: RFC 7515 §5.1 step 8 and §7.1.
-- source:
--   RFC 7515 section 5.1 step 8 and section 7.1 (https://www.rfc-editor.org/rfc/rfc7515.html#section-7.1)

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- Parsing the compact serialization of a header, a payload and a signature returns them. -/
theorem parse_compact (h p s : List Byte) :
    parse (compact h p s) = some (h, p, s) := by sorry

end JwsCompact
