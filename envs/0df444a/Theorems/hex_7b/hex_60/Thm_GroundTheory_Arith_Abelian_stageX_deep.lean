-- Prove2me | Theorems.hex_7b.hex_60.Thm_GroundTheory_Arith_Abelian_stageX_deep
-- name    : GroundTheory.Arith.Abelian.stageX_deep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:47:49.61519+00:00
-- url     : https://prove2.me/theorems/7b60bfb6-5860-5bd4-a94b-58d4684c70e9
-- title:
--   Abelian: stage X deep
-- statement:
--   The Abelian construction uses the stage X deep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L82-L95

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.stageX_deep {j : ℕ} (hj : 2 ≤ j) (hS : StageX π j W) {x y : 𝒪}
    (e : W.toAffine.Equation x y) (hx : π ^ 2 ∣ x) (hy : π ∣ y) : π ^ j ∣ x ∧ π ^ (j + 1) ∣ y := by sorry
