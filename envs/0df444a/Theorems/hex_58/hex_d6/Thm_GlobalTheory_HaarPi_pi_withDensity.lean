-- Prove2me | Theorems.hex_58.hex_d6.Thm_GlobalTheory_HaarPi_pi_withDensity
-- name    : GlobalTheory.HaarPi.pi_withDensity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:56:40.572263+00:00
-- url     : https://prove2.me/theorems/58d6cf96-b45d-5643-abd7-e0cff34bdb92
-- title:
--   Haar Pi: pi with Density
-- statement:
--   The Haar Pi construction uses the pi with Density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocal.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocal.lean#L47-L67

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

theorem GlobalTheory.HaarPi.pi_withDensity {ι E : Type*} [Fintype ι] [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : E → ℝ≥0∞) (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    (Measure.pi fun _ : ι => μ.withDensity f) =
      (Measure.pi fun _ : ι => μ).withDensity fun x => ∏ i, f (x i) := by sorry
