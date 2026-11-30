-- Prove2me | Theorems.hex_58.hex_28.Thm_P2M_GroundTheory_Heights__Heights_DualCurvePointAlt_eval__ratio_eq_zero_of_le_870ab3fe7cbc
-- name    : P2M_GroundTheory_Heights__Heights_DualCurvePointAlt_eval__ratio_eq_zero_of_le_870ab3fe7cbc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T03:39:52.847777+00:00
-- url     : https://prove2.me/theorems/582819d3-0b5a-4d7b-bc8c-5b06be8ec708
-- title:
--   P2 M Ground Theory Heights  Heights Dual Curve Point Alt eval  ratio eq zero of le 870ab3fe7cbc: P2 M Ground Theory Heights  Heights Dual Curve Point Alt eval  ratio eq zero of le 870ab3fe7cbc
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Curve Point Alt eval  ratio eq zero of le 870ab3fe7cbc construction uses the P2 M Ground Theory Heights  Heights Dual Curve Point Alt eval  ratio eq zero of le 870ab3fe7cbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualCurvePoint.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualCurvePoint.lean#L134-L140

import Mathlib
import Definitions.hex_3d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_IsArithVarBotDualBlocksUnit
import Definitions.hex_61.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveDegree
import Definitions.hex_15.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveComplexPoint
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_0d.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagBundleSt
import Definitions.hex_01.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockPoints
import Definitions.hex_e7.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualCurvePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualCurvePointAlt
variable {B : Type} [Fintype B] {ι : B → Type} [∀ k, Fintype (ι k)]
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_DualCurvePointAlt_eval__ratio_eq_zero_of_le_870ab3fe7cbc {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L]
    {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → L} (hyz : mCoordIdeal y ≤ mCoordIdeal z) (d : ∀ k, ι k)
    (hyd : ∀ k, y ⟨k, d k⟩ ≠ 0) (hzd : ∀ k, z ⟨k, d k⟩ ≠ 0) {g : MvPolynomial (Σ k, ι k) ℚ}
    (hg0 : eval₂ (Rat.castHom Ω) (fun p => y p / y ⟨p.1, d p.1⟩) g = 0) :
    eval₂ (Rat.castHom L) (fun p => z p / z ⟨p.1, d p.1⟩) g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualCurvePointAlt».«eval₂_ratio_eq_zero_of_le» := P2M_GroundTheory_Heights__Heights_DualCurvePointAlt_eval__ratio_eq_zero_of_le_870ab3fe7cbc
