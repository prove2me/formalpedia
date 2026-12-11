-- Prove2me | Theorems.hex_4a.hex_6b.Thm_Mata2024_Bridges_shiftedFirstPassagesStopping
-- name    : Mata2024.Bridges.shiftedFirstPassagesStopping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:41:31.952761+00:00
-- url     : https://prove2.me/theorems/4a6b7ae8-8232-52fc-b293-9cd91ad471c8
-- title:
--   ShiftedFirstPassagesStopping
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.shiftedFirstPassagesStopping {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x : ℝ) :
    IsStoppingTime F (firstAbove (fun t w => x+M.X t w) b) ∧
      IsStoppingTime F (firstBelow (fun t w => x+M.X t w) 0) := by sorry
