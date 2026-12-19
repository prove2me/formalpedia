-- Prove2me | Theorems.hex_83.hex_54.Thm_JwsEd25519Curve_zero_onCurve
-- name    : JwsEd25519Curve.zero_onCurve
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:18:52.807423+00:00
-- url     : https://prove2.me/theorems/835482df-aae9-580b-9dc8-119b8c4d6320
-- title:
--   Ed25519: the neutral point (0,1) is on the curve
-- statement:
--   $(0,1)$ satisfies $-x^2+y^2=1+dx^2y^2$. Source: RFC 8032 §5.1.4, "The neutral point is (0,1)".
-- source:
--   RFC 8032 section 5.1.4 ("The neutral point is (0,1)")

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The neutral point (0, 1) is on the curve. -/
theorem zero_onCurve :
    OnCurve zero := by sorry

end JwsEd25519Curve
