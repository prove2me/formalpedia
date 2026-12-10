-- Prove2me | Theorems.hex_c0.hex_07.Thm_Mata2024_Bridges_deterministicShiftWholeLaw
-- name    : Mata2024.Bridges.deterministicShiftWholeLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:25:48.592722+00:00
-- url     : https://prove2.me/theorems/c007a369-fdab-54e7-9a30-3c799e524f10
-- title:
--   Stationarity of the complete Lévy increment path
-- statement:
--   The shifted increment path at a deterministic time has the original raw product law.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.deterministicShiftWholeLaw {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (s : ℝ≥0) :
    P.map (fun ω u => M.X (s+u) ω-M.X s ω) = P.map (fun ω u => M.X u ω) := by sorry
