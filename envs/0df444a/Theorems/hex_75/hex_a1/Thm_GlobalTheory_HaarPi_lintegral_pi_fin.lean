-- Prove2me | Theorems.hex_75.hex_a1.Thm_GlobalTheory_HaarPi_lintegral_pi_fin
-- name    : GlobalTheory.HaarPi.lintegral_pi_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:56:20.721314+00:00
-- url     : https://prove2.me/theorems/75a1a5e0-4ca7-5346-9622-5faf0f5a9558
-- title:
--   Haar Pi: lintegral pi fin
-- statement:
--   The Haar Pi construction uses the lintegral pi fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocal.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocal.lean#L11-L30

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteGLHaarMeasureEqPiLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.HaarPi

theorem GlobalTheory.HaarPi.lintegral_pi_fin {E : Type*} [MeasurableSpace E] (n : ℕ) (μ : Measure E) [SigmaFinite μ]
    (f : Fin n → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → E, ∏ i, f i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ t, f i t ∂μ := by sorry
