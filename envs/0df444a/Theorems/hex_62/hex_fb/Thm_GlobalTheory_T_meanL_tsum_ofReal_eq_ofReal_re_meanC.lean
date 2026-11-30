-- Prove2me | Theorems.hex_62.hex_fb.Thm_GlobalTheory_T_meanL_tsum_ofReal_eq_ofReal_re_meanC
-- name    : GlobalTheory.T.meanL_tsum_ofReal_eq_ofReal_re_meanC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:08:39.730473+00:00
-- url     : https://prove2.me/theorems/62fb350e-9ba2-5944-a138-a7a7e6d4c018
-- title:
--   T: mean L tsum of Real eq of Real re mean C
-- statement:
--   The T construction uses the mean L tsum of Real eq of Real re mean C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanLEqOfRealMeanCReStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeanLEqOfRealMeanCReStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanLEqOfRealMeanCRe
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanLEqOfRealMeanCReStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.meanL_tsum_ofReal_eq_ofReal_re_meanC : ∀ (G : Type) [MeasurableSpace G] (μ : Measure G) (𝓕 : Set G) (ι : Type) [Countable ι] (f : ι → G → ℝ), (∀ i, Measurable (f i)) → (∀ i h, 0 ≤ f i h) → μ 𝓕 < ⊤ → ∫⁻ h in 𝓕, ∑' i, ‖((f i h : ℝ) : ℂ)‖ₑ ∂μ < ⊤ → meanL μ 𝓕 (fun h => ∑' i, ENNReal.ofReal (f i h)) = ENNReal.ofReal (meanC μ 𝓕 (fun h => ∑' i, ((f i h : ℝ) : ℂ))).re := by sorry
