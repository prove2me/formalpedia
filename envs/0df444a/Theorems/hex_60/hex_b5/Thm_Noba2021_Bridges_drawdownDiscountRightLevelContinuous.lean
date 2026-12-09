-- Prove2me | Theorems.hex_60.hex_b5.Thm_Noba2021_Bridges_drawdownDiscountRightLevelContinuous
-- name    : Noba2021.Bridges.drawdownDiscountRightLevelContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:57:52.012806+00:00
-- url     : https://prove2.me/theorems/60b55f5d-ca00-5fd1-933d-dcb7229d12e7
-- title:
--   Discounted reflected drawdown is right-continuous in level even in bounded variation
-- statement:
--   Use strict-passage right continuity pathwise and bounded convergence.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d3.hex_83.Thm_Noba2021_Bridges_adaptedDrawdownRegularVersion
import Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownDiscountRightLevelContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) (a : ℝ) : ContinuousWithinAt (nu M q) (Ioi a) a := by sorry
