-- Prove2me | Theorems.hex_76.hex_36.Thm_GlobalTheory_T_lintegral_unipotentCell_pos_lt_top_continuous
-- name    : GlobalTheory.T.lintegral_unipotentCell_pos_lt_top_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:28:01.765912+00:00
-- url     : https://prove2.me/theorems/76364c33-6700-5643-ae62-be1a0a75b180
-- title:
--   T: lintegral unipotent Cell pos lt top continuous
-- statement:
--   The T construction uses the lintegral unipotent Cell pos lt top continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuousStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuousStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_a8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuousStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CellDec
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_unipotentCell_pos_lt_top_continuous : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (μ : Measure (GA E n)) [μ.IsHaarMeasure] (S : Finset (HeightOneSpectrum (𝓞 E))) (𝓕 : Set (GA E n)), IsFundamentalDomain (NE E n) 𝓕 μ → ∀ B : ℝ → GA E n → ℝ, Continuous (Function.uncurry B) → (∀ x g, 0 ≤ B x g) → (∀ x, 0 < B x 1) → (∀ x, ∀ u ∈ NA E n, ∀ g, B x (u * g) = B x g) → (∃ K : Set (GA E n), IsCompact K ∧ ∀ x g, g ∈ C0 E n S → B x g ≠ 0 → ∃ u ∈ NA E n, u * g ∈ K) → (∀ x, 0 < ∫⁻ g in 𝓕 ∩ C0 E n S, ENNReal.ofReal (B x g) ∂μ ∧ ∫⁻ g in 𝓕 ∩ C0 E n S, ENNReal.ofReal (B x g) ∂μ < ⊤) ∧ Continuous fun x => (∫⁻ g in 𝓕 ∩ C0 E n S, ENNReal.ofReal (B x g) ∂μ).toReal := by sorry
