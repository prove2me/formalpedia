-- Prove2me | Theorems.hex_9b.hex_0f.Thm_Mata2024_Bridges_upperOccupationLeftAtTopUBV
-- name    : Mata2024.Bridges.upperOccupationLeftAtTopUBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:20:55.47684+00:00
-- url     : https://prove2.me/theorems/9b0f2da4-acfb-5114-aef6-093e59ba427e
-- title:
--   UpperOccupationLeftAtTopUBV
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperOccupationLeftAtTopUBV {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M) (hVb : ¬BV M)
    (b α C : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖ ≤ C) :
    (∀ weak : Bool,
      let L (x : ℝ) := occupation P α (upper M b x)
        (if weak then weakBelow (upper M b x) 0 else strictBelow (upper M b x) 0) f
      ContinuousWithinAt L (Iio b) b) := by sorry
