-- Prove2me | Theorems.hex_70.hex_cd.Thm_JwsEd448Enc_splitPoint_encodePoint
-- name    : JwsEd448Enc.splitPoint_encodePoint
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:23:00.118604+00:00
-- url     : https://prove2.me/theorems/70cd0ecb-a99a-596b-a792-c61b6ad498cd
-- title:
--   Ed448 point decoding step 1 inverts encoding
-- statement:
--   For all $x,y\in\mathbb N$ with $y<p$, `splitPoint (encodePoint x y) = some (y, x mod 2)`: reading the 57 octets as a little-endian integer, bit 455 is $x \bmod 2$ and clearing it gives $y$, which is below $p$ so decoding does not fail. No bound on $x$ is assumed (only $x \bmod 2$ is used). Source: RFC 8032 §5.2.2 and §5.2.3 step 1.
-- source:
--   RFC 8032 sections 5.2.2 and 5.2.3 step 1

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- Decoding step 1 recovers y and the parity bit of x from an encoded point. -/
theorem splitPoint_encodePoint (x y : ℕ) (hy : y < p) :
    splitPoint (encodePoint x y) = some (y, x % 2) := by sorry

end JwsEd448Enc
