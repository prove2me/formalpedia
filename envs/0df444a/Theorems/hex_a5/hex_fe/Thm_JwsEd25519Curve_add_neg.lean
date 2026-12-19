-- Prove2me | Theorems.hex_a5.hex_fe.Thm_JwsEd25519Curve_add_neg
-- name    : JwsEd25519Curve.add_neg
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:20:19.173485+00:00
-- url     : https://prove2.me/theorems/a5feed5f-65bb-5bd6-8553-435a181d222e
-- title:
--   Ed25519: P + (-P) = (0,1)
-- statement:
--   For $P=(x,y)$ on the curve, `add P (neg P) = (0,1)` where `neg P = (-x, y)`. The $x$-coordinate is $0$ and the $y$-coordinate is $\frac{y^2-x^2}{1+dx^2y^2}=1$ by the curve equation.
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- Adding (-x, y) to a curve point (x, y) gives the neutral point. -/
theorem add_neg (P : Fp × Fp) (hP : OnCurve P) :
    add P (neg P) = zero := by sorry

end JwsEd25519Curve
