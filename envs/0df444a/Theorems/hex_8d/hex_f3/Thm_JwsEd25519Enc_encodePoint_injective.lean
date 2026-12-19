-- Prove2me | Theorems.hex_8d.hex_f3.Thm_JwsEd25519Enc_encodePoint_injective
-- name    : JwsEd25519Enc.encodePoint_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:08:03.239478+00:00
-- url     : https://prove2.me/theorems/8df39034-8527-51b0-8307-d4f1f4c6b95b
-- title:
--   Ed25519 point encoding determines y and the parity of x
-- statement:
--   For all $x,y,x',y'$ with $y<p$ and $y'<p$, if `encodePoint x y = encodePoint x' y'` then $y=y'$ and $x\bmod 2=x'\bmod 2$. Source: RFC 8032 §5.1.2.
-- source:
--   RFC 8032 section 5.1.2

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- For y, y' < p, the encoding determines y and the parity of x. -/
theorem encodePoint_injective (x y x' y' : ℕ) (hy : y < p) (hy' : y' < p)
    (e : encodePoint x y = encodePoint x' y') :
    y = y' ∧ x % 2 = x' % 2 := by sorry

end JwsEd25519Enc
