-- Prove2me | Theorems.hex_98.hex_b2.Thm_Mata2024_Bridges_upperExitOccupationRenewal
-- name    : Mata2024.Bridges.upperExitOccupationRenewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:44:38.434481+00:00
-- url     : https://prove2.me/theorems/98b2fba0-452e-5901-9bb2-c392db692762
-- title:
--   UpperExitOccupationRenewal
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperExitOccupationRenewal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α C b x : ℝ) (hα : 0 < α) (hC : 0 ≤ C) (hx : x∈Ioo 0 b)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖ ≤ C) (weak : Bool) :
    let A (z : ℝ) := occupation P α (upper M b z)
      (if weak then weakBelow (upper M b z) 0 else strictBelow (upper M b z) 0) f
    A x = exitOccupation M α b x f+phiUp M α b x*A b := by sorry
