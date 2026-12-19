-- Prove2me | Theorems.hex_5f.hex_c3.Thm_JwsEd448Enc_encodePoint_final_octet
-- name    : JwsEd448Enc.encodePoint_final_octet
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:23:39.876617+00:00
-- url     : https://prove2.me/theorems/5fc34449-6b22-5cf0-abca-4c68d5d5c2c5
-- title:
--   Ed448 point encoding: final octet and low 56 octets
-- statement:
--   For all $x,y$ with $y<p$: the final (57th) octet of `encodePoint x y` is the byte $128\,(x \bmod 2)$, that is $0$ if $x$ is even and $128$ (only bit 7 set, the most significant bit of the final octet) if $x$ is odd; and the little-endian integer formed by the first 56 octets is exactly $y$. So the seven low bits of the final octet are zero. Source: RFC 8032 §5.2.2 ("The final octet is always zero" before the sign bit is copied there).
-- source:
--   RFC 8032 section 5.2.2

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- The final octet of an Ed448 point encoding is 0 or 128 and the first 56 octets hold y. -/
theorem encodePoint_final_octet (x y : ℕ) (hy : y < p) :
    (encodePoint x y).getLast? = some (byteOf (128 * (x % 2))) ∧
    leValue ((encodePoint x y).take 56) = y := by sorry

end JwsEd448Enc
