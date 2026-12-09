-- Prove2me | Theorems.hex_71.hex_e7.Thm_Noba2021_Bridges_drawdownDiscountAtZero
-- name    : Noba2021.Bridges.drawdownDiscountAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:21:02.036031+00:00
-- url     : https://prove2.me/theorems/71e7c791-373a-5aad-a031-523658479de9
-- title:
--   Discounted drawdown passage tends to one at zero width
-- statement:
--   Regularity of the negative half-line forces small drawdowns at arbitrarily early times.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownDiscountAtZero {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) (hB : ¬ BV M) : Tendsto (nu M q) (𝓝[>]0) (𝓝 1) := by sorry
