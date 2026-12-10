-- Prove2me | Theorems.hex_bc.hex_69.Thm_Mata2024_Bridges_unitRationalShiftLaw
-- name    : Mata2024.Bridges.unitRationalShiftLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:42:12.642964+00:00
-- url     : https://prove2.me/theorems/bc6989c3-7fa4-5781-8316-a2922ccbcca6
-- title:
--   Stationarity of the countable unit-oscillation mean
-- statement:
--   The mean of the unit envelope is independent of the deterministic starting epoch.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.unitRationalShiftLaw {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (s : ℝ≥0) :
    (∫⁻ ω, ⨆ r : ℚ, ENNReal.ofReal
      (|M.X (s + min 1 (Real.toNNReal (r : ℝ))) ω-M.X s ω|) ∂P) =
    ∫⁻ ω, ⨆ r : ℚ, ENNReal.ofReal (|M.X (min 1 (Real.toNNReal (r : ℝ))) ω|) ∂P := by sorry
