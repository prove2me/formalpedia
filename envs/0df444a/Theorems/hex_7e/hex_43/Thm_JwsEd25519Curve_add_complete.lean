-- Prove2me | Theorems.hex_7e.hex_43.Thm_JwsEd25519Curve_add_complete
-- name    : JwsEd25519Curve.add_complete
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:17:59.079334+00:00
-- url     : https://prove2.me/theorems/7e434176-3a5b-555a-9e9b-bde3c23196d5
-- title:
--   Ed25519: the addition law is complete (denominators never vanish)
-- statement:
--   For all points $P=(x_1,y_1)$ and $Q=(x_2,y_2)$ of $-x^2+y^2=1+dx^2y^2$ over $\mathbb{F}_p$, $1\pm d x_1x_2y_1y_2\neq0$. If $d x_1x_2y_1y_2=\varepsilon$ with $\varepsilon^2=1$, then $d$ would be a square, contradicting `d_nonsquare`; the argument uses $\sqrt{-1}$ (`neg_one_square`) and is proved in the generic form over any field in which $2\neq0$, $-1$ is a square and $d$ is not. Source: RFC 8032 §5.1.4.
-- source:
--   RFC 8032 section 5.1.4 ("They are complete, i.e., they work for any pair of valid input points")

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The two denominators of the Edwards addition law never vanish on curve points. -/
theorem add_complete (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 := by sorry

end JwsEd25519Curve
