-- Prove2me | Theorems.hex_9a.hex_2d.Thm_GlobalTheory_HaarPi_lintegral_pi_prod
-- name    : GlobalTheory.HaarPi.lintegral_pi_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:56:20.90113+00:00
-- url     : https://prove2.me/theorems/9a2d481c-6623-5c10-a122-fcce29253aea
-- title:
--   Haar Pi: lintegral pi prod
-- statement:
--   The Haar Pi construction uses the lintegral pi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocal.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocal.lean#L32-L45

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

theorem GlobalTheory.HaarPi.lintegral_pi_prod {ι E : Type*} [Fintype ι] [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → E, ∏ i, f i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ t, f i t ∂μ := by sorry
