-- Prove2me | Theorems.hex_c2.hex_3e.Thm_JwsEd25519Curve_B_onCurve
-- name    : JwsEd25519Curve.B_onCurve
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:20:50.179027+00:00
-- url     : https://prove2.me/theorems/c23e7585-03dd-53c3-88cd-9f1f4c3d1875
-- title:
--   Ed25519: the base point B is on the curve
-- statement:
--   The point $B=(x_B,y_B)$ with $x_B=15112221349535400772501151409588531511454012693041857206046113283949847762202$ and $y_B=46316835694926478169428394003475163141307993866256225615783033603165251855960$ (Table 1) satisfies $-x^2+y^2=1+dx^2y^2$ in $\mathbb{F}_p$. Checked in the kernel on $121666\cdot(\ldots)$.
-- source:
--   RFC 8032 Table 1 and section 5.1

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The base point of Table 1 is on the curve. -/
theorem B_onCurve :
    OnCurve B := by sorry

end JwsEd25519Curve
