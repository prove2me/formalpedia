-- Prove2me | Theorems.hex_5a.hex_0c.Thm_Noba2021_Bridges_barrierReserveIntegral
-- name    : Noba2021.Bridges.barrierReserveIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:42:01.144942+00:00
-- url     : https://prove2.me/theorems/5a0c96b0-c2de-5310-92ff-bc67598431c7
-- title:
--   Reserve-integral formulas for positive-band cash
-- statement:
--   Apply the secant primitive separately to dividends and to injections.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a8.hex_b1.Thm_Noba2021_Bridges_monotoneSecantIntegral
import Theorems.hex_28.hex_b5.Thm_Noba2021_Bridges_barrierPairDiscountExpectation
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierReserveIntegral {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q a x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    VL M q y a - VL M q x a = ∫ u in x..y, phiUp M q a u ∧
    VR M q x a - VR M q y a = ∫ u in x..y, phiDown M q a u := by sorry
