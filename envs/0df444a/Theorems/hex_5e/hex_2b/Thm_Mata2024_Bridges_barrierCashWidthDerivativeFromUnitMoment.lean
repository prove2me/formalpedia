-- Prove2me | Theorems.hex_5e.hex_2b.Thm_Mata2024_Bridges_barrierCashWidthDerivativeFromUnitMoment
-- name    : Mata2024.Bridges.barrierCashWidthDerivativeFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:53.966029+00:00
-- url     : https://prove2.me/theorems/5e2b66f3-b3b8-548b-b7d9-6e74e9f2642c
-- title:
--   barrierCashWidthDerivativeFromUnitMoment
-- statement:
--   The right derivatives of both discounted regulator values with respect to the width have the stated renewal-ratio formulas.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.barrierCashWidthDerivativeFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Integrable (M.X 1) P)
    (q : ℝ) (hq : 0 < q) (x a : ℝ) (ha : 0 < a) :
    let den := 1 - nu M q a * nuX M q 0 a;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a / den)) ∧
    Tendsto (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a * nu M q a / den)) := by sorry
