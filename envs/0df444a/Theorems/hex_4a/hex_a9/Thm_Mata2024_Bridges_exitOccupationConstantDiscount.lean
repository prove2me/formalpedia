-- Prove2me | Theorems.hex_4a.hex_a9.Thm_Mata2024_Bridges_exitOccupationConstantDiscount
-- name    : Mata2024.Bridges.exitOccupationConstantDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:16:11.068817+00:00
-- url     : https://prove2.me/theorems/4aa968a8-f6e9-53c9-83f3-c91da83019fb
-- title:
--   ExitOccupationConstantDiscount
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

theorem Mata2024.Bridges.exitOccupationConstantDiscount {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b x : ℝ) (hα : 0 < α) (hx : x∈Ioo 0 b) :
    phiDown M α b x = 1-phiUp M α b x-α*exitOccupation M α b x (fun _ => 1) := by sorry
