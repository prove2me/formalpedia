-- Prove2me | Theorems.hex_9b.hex_fa.Thm_GlobalTheory_NormDescent_exists_field
-- name    : GlobalTheory.NormDescent.exists_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:05.65695+00:00
-- url     : https://prove2.me/theorems/9bfaa20b-2cef-5953-9263-3f5eeceb8a81
-- title:
--   Norm Descent: exists field
-- statement:
--   The Norm Descent construction uses the exists field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L69-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L69-L103

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent

theorem GlobalTheory.NormDescent.exists_field {X : Type} [AddCommGroup X] [Module.Finite ℤ X] (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k]
    (u : X → ℂˣ) {n : ℕ} (hn : 0 < n) (hE : ∀ x, u (-x) * (u x)⁻¹ ∈ unitsIn k)
    (hB : ∀ a a' b, polar u (a + a') b * (polar u a b * polar u a' b)⁻¹ ∈ unitsIn k)
    (hK : ∀ a b, polar u (n • a) (n • b) ∈ unitsIn k) :
    ∃ k₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ k₂ ∧ k ≤ k₂ ∧ ∀ x, (u x : ℂ) ∈ k₂ := by sorry
