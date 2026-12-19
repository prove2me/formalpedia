-- Prove2me | Theorems.hex_c6.hex_3a.Thm_JwsEd448Enc_sigBytes_length
-- name    : JwsEd448Enc.sigBytes_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:37:20.487567+00:00
-- url     : https://prove2.me/theorems/c63a56c1-b878-56d0-9024-4dac31998faa
-- title:
--   Ed448 signature length
-- statement:
--   For all $x,y,S$, `sigBytes x y S` (the 57 octets of the encoded point followed by the 57 octets of the encoded scalar) has exactly $114$ octets. Source: RFC 8032 §5.2.6 step 6.
-- source:
--   RFC 8032 section 5.2.6 step 6

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- An Ed448 signature R || S has 114 octets. -/
theorem sigBytes_length (x y S : ℕ) :
    (sigBytes x y S).length = 114 := by sorry

end JwsEd448Enc
