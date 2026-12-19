-- Prove2me | Theorems.hex_78.hex_5a.Thm_JwsEd25519Curve_add_comm
-- name    : JwsEd25519Curve.add_comm
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:19:34.266299+00:00
-- url     : https://prove2.me/theorems/785a2732-1e03-5c59-be43-b8ec9d7cfa68
-- title:
--   Ed25519: the addition law is commutative
-- statement:
--   For all pairs $P,Q$ (on the curve or not), `add P Q = add Q P`: both coordinates of the affine law are symmetric in the two points.
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The addition law is commutative. -/
theorem add_comm (P Q : Fp × Fp) :
    add P Q = add Q P := by sorry

end JwsEd25519Curve
