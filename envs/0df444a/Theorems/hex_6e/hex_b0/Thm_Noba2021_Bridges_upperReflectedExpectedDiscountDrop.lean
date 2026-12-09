-- Prove2me | Theorems.hex_6e.hex_b0.Thm_Noba2021_Bridges_upperReflectedExpectedDiscountDrop
-- name    : Noba2021.Bridges.upperReflectedExpectedDiscountDrop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:04:16.788957+00:00
-- url     : https://prove2.me/theorems/6eb0b049-d4e3-501e-a05c-f5c0e6b025af
-- title:
--   A larger interval's lower-exit transform bounds the drop of reflected discount
-- statement:
--   Integrate the pathwise drop inequality after using common upper-record coalescence.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_85.hex_bf.Thm_Noba2021_Bridges_upperReflectedDiscountIntegrable
import Theorems.hex_e3.hex_43.Thm_Noba2021_Bridges_reflectedExitPairCoalescence
import Theorems.hex_af.hex_d7.Thm_Noba2021_Bridges_reflectedDiscountDropComparison
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.upperReflectedExpectedDiscountDrop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a b x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Icc 0 a) (hxy : x ≤ y) :
    let R (z : ℝ) := ∫ ω, disc q (firstBelow (upper M a z) 0 ω) ∂P
    R x-R y ≤ phiDown M q b x-phiDown M q b y := by sorry
