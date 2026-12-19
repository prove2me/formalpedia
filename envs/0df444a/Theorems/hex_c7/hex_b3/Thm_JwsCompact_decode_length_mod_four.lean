-- Prove2me | Theorems.hex_c7.hex_b3.Thm_JwsCompact_decode_length_mod_four
-- name    : JwsCompact.decode_length_mod_four
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:11:22.741295+00:00
-- url     : https://prove2.me/theorems/c7b319ba-78e3-5cfd-9492-6efa65c83a69
-- title:
--   A base64url string of length 1 mod 4 is rejected
-- statement:
--   For every string $s$ (of arbitrary characters) whose length is congruent to $1$ modulo $4$, `decode s = none`: the strict decoder rejects it. Source: RFC 7515 Appendix C ("if the length mod 4 is 1, the input is malformed").
-- source:
--   RFC 7515 Appendix C (https://www.rfc-editor.org/rfc/rfc7515.html#appendix-C): if the length mod 4 is 1, the input is malformed

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- RFC 7515 Appendix C: a base64url string whose length is 1 mod 4 is malformed. -/
theorem decode_length_mod_four (s : List Char) (h : s.length % 4 = 1) :
    decode s = none := by sorry

end JwsCompact
