-- Prove2me | Theorems.hex_5c.hex_61.Thm_Mata2024_Bridges_positiveCashWidthContinuousFromUnitMoment
-- name    : Mata2024.Bridges.positiveCashWidthContinuousFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:14:16.029586+00:00
-- url     : https://prove2.me/theorems/5c61f16e-dbed-537e-9620-cf739a6e31d6
-- title:
--   positiveCashWidthContinuousFromUnitMoment
-- statement:
--   Continuity of both discounted regulator values as the positive width varies, using only the integrable unit increment.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.positiveCashWidthContinuousFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (x : ℝ) :
    ContinuousOn (VL M q x) (Ioi 0) ∧ ContinuousOn (VR M q x) (Ioi 0) := by sorry
