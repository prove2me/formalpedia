-- Prove2me | Theorems.hex_b9.hex_43.Thm_GroundTheory_Arith_Abelian_zwPoly_neg_mul
-- name    : GroundTheory.Arith.Abelian.zwPoly_neg_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:02.714613+00:00
-- url     : https://prove2.me/theorems/b943faa3-b9a8-5bc0-b05e-cd89e35f5dda
-- title:
--   Abelian: zw Poly neg mul
-- statement:
--   The Abelian construction uses the zw Poly neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L12-L15

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)

theorem GroundTheory.Arith.Abelian.zwPoly_neg_mul {z w e : A} (he : (1 - V.a₁ * z - V.a₃ * w) * e = 1) :
    zwPoly V (-z * e) (-w * e) = -e ^ 3 * zwPoly V z w := by sorry
