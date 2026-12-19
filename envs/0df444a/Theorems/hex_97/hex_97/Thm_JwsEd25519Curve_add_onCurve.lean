-- Prove2me | Theorems.hex_97.hex_97.Thm_JwsEd25519Curve_add_onCurve
-- name    : JwsEd25519Curve.add_onCurve
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:18:23.620692+00:00
-- url     : https://prove2.me/theorems/9797ba4e-d396-5a6c-819a-0c5a36332f5f
-- title:
--   Ed25519: the sum of two points is on the curve
-- statement:
--   For points $P,Q$ on $-x^2+y^2=1+dx^2y^2$ over $\mathbb{F}_p$, `add P Q` (the affine law $x_3=\frac{x_1y_2+x_2y_1}{1+dx_1x_2y_1y_2}$, $y_3=\frac{y_1y_2+x_1x_2}{1-dx_1x_2y_1y_2}$) lies on the curve. The denominators are nonzero by `add_complete`. Source: RFC 8032 §5.1.4.
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The sum of two curve points is a curve point. -/
theorem add_onCurve (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    OnCurve (add P Q) := by sorry

end JwsEd25519Curve
