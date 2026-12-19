-- Prove2me | Theorems.hex_7d.hex_07.Thm_JwsEd25519Curve_rfcDbl_agrees
-- name    : JwsEd25519Curve.rfcDbl_agrees
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:21:45.544817+00:00
-- url     : https://prove2.me/theorems/7d0782de-67da-5b8b-a898-606c1f7d6480
-- title:
--   Ed25519: the RFC 8032 doubling formulas compute P + P
-- statement:
--   For a point $P$ on the curve, the doubling formulas $A=X_1^2$, $B=Y_1^2$, $C=2Z_1^2$, $H=A+B$, $E=H-(X_1+Y_1)^2$, $G=A-B$, $F=C+G$, $X_3=EF$, $Y_3=GH$, $T_3=EH$, $Z_3=FG$ applied to $(x,y,1,xy)$ give $Z_3\neq0$ and the affine point $(X_3/Z_3,Y_3/Z_3)=P+P$. Source: RFC 8032 §5.1.4.
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The doubling formulas of RFC 8032 section 5.1.4 compute P + P, with Z nonzero. -/
theorem rfcDbl_agrees (P : Fp × Fp) (hP : OnCurve P) :
    (rfcDbl (toExt P)).Z ≠ 0 ∧ toAff (rfcDbl (toExt P)) = add P P := by sorry

end JwsEd25519Curve
