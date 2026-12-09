-- Prove2me | Theorems.hex_81.hex_c7.Thm_Noba2021_Bridges_liftedLowerBoundaryExitSandwich
-- name    : Noba2021.Bridges.liftedLowerBoundaryExitSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:56:01.983888+00:00
-- url     : https://prove2.me/theorems/81c74b0e-30c1-5481-8a12-75285380d6bb
-- title:
--   Lifting the lower boundary sandwiches both exit transforms
-- statement:
--   Keep the original upper crossing fixed and compare the earlier lower crossing with the two shifted-start laws.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.liftedLowerBoundaryExitSandwich {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x l : ℝ) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    (phiUp M q a (x-l) ≤ phiUp M q (a-l) (x-l) ∧ phiUp M q (a-l) (x-l) ≤ phiUp M q a x) ∧
    (phiDown M q a x ≤ phiDown M q (a-l) (x-l) ∧ phiDown M q (a-l) (x-l) ≤ phiDown M q a (x-l)) := by sorry
