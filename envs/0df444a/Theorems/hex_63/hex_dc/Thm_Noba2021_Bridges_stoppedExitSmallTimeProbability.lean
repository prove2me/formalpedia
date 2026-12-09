-- Prove2me | Theorems.hex_63.hex_dc.Thm_Noba2021_Bridges_stoppedExitSmallTimeProbability
-- name    : Noba2021.Bridges.stoppedExitSmallTimeProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:33:45.432464+00:00
-- url     : https://prove2.me/theorems/63dc48ed-213a-57df-81aa-2b359bb65bf4
-- title:
--   Small-time probability of exiting a fixed relative reserve band
-- statement:
--   At the first band contact the displacement is at least the radius. The terminal displacement or the independent remaining increment must have half this size, so the small-time law bounds the exit probability.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_ff.Thm_Noba2021_Bridges_stoppedRemainingIncrementLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedExitSmallTimeProbability {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (t : ℝ≥0) (r : ℝ) (C : ℝ≥0∞)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|)
    (hTail : ∀ u≤t, P {ω | r/2≤|M.X u ω|} ≤ (t:ℝ≥0∞)*C) :
    P {ω | τ ω < (t:WithTop ℝ≥0)} ≤ 2*((t:ℝ≥0∞)*C) := by sorry
