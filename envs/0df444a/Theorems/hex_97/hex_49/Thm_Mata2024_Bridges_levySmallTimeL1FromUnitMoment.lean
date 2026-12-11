-- Prove2me | Theorems.hex_97.hex_49.Thm_Mata2024_Bridges_levySmallTimeL1FromUnitMoment
-- name    : Mata2024.Bridges.levySmallTimeL1FromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:49.627783+00:00
-- url     : https://prove2.me/theorems/9749523d-8b77-50b0-9e09-b94caa6ef7fd
-- title:
--   levySmallTimeL1FromUnitMoment
-- statement:
--   The expected absolute Lévy increment tends to zero as time tends to zero, assuming the integrable unit increment only.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.levySmallTimeL1FromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, |M.X t ω| ∂P) (𝓝 0) (𝓝 0) := by sorry
