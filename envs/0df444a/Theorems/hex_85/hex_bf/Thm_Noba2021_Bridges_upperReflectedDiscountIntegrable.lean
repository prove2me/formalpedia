-- Prove2me | Theorems.hex_85.hex_bf.Thm_Noba2021_Bridges_upperReflectedDiscountIntegrable
-- name    : Noba2021.Bridges.upperReflectedDiscountIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:58:37.895089+00:00
-- url     : https://prove2.me/theorems/85bf8e30-1018-5b8f-8e21-027e6ccd6dde
-- title:
--   Strict upper-reflected exit discount is integrable
-- statement:
--   Take the measurable running-supremum version and the almost-sure bounded discounted payoff.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.upperReflectedDiscountIntegrable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a l x : ℝ) (hq : 0 < q) :
    Integrable (fun ω => disc q (firstBelow (upper M a x) l ω)) P := by sorry
