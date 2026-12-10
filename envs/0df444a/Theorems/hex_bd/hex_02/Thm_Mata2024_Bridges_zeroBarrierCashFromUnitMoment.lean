-- Prove2me | Theorems.hex_bd.hex_02.Thm_Mata2024_Bridges_zeroBarrierCashFromUnitMoment
-- name    : Mata2024.Bridges.zeroBarrierCashFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:50.832077+00:00
-- url     : https://prove2.me/theorems/bd021523-cc9e-50b8-a156-940b6a4b290e
-- title:
--   zeroBarrierCashFromUnitMoment
-- statement:
--   In bounded variation the zero barrier has finite discounted regulators under the unit moment assumption.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.zeroBarrierCashFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (x : ℝ) (hBV : BV M) :
    Admissible M q x (barrier M 0 x) ∧ dividendNPV P q (barrier M 0 x) < ⊤ ∧
      injectionNPV P q (barrier M 0 x) < ⊤ := by sorry
