-- Prove2me | Theorems.hex_84.hex_c9.Thm_Noba2021_Bridges_widthDerivativeFromSqueeze
-- name    : Noba2021.Bridges.widthDerivativeFromSqueeze
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:47:21.541197+00:00
-- url     : https://prove2.me/theorems/84c9f080-53b7-5776-861e-fe632d3ce87e
-- title:
--   Width derivatives from the two-width renewal bounds
-- statement:
--   Noba’s narrow-band upper bounds and wide-band lower bounds converge to the same discounted renewal sums by right continuity, giving both exact right derivatives.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ea.hex_ba.Thm_Noba2021_Bridges_lowerExitDiscountRightContinuous
import Theorems.hex_60.hex_b5.Thm_Noba2021_Bridges_drawdownDiscountRightLevelContinuous
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.widthDerivativeFromSqueeze {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    let den (b : ℝ) := 1-nu M q b*nuX M q 0 b
    let l (b : ℝ) := nuX M q x b / den b
    let r (b : ℝ) := nuX M q x b*nu M q b / den b
    (∀ ε > 0, l (a+ε) ≤ (VL M q x a-VL M q x (a+ε))/ε ∧
       (VL M q x a-VL M q x (a+ε))/ε ≤ l a ∧
       r (a+ε) ≤ (VR M q x a-VR M q x (a+ε))/ε ∧
       (VR M q x a-VR M q x (a+ε))/ε ≤ r a) →
    0 < den a ∧
    Tendsto (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) (𝓝[>]0) (𝓝 (-l a)) ∧
    Tendsto (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) (𝓝[>]0) (𝓝 (-r a)) := by sorry
