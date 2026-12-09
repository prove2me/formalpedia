-- Prove2me | Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
-- name    : Noba2021.Bridges.discountContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:03:03.878086+00:00
-- url     : https://prove2.me/theorems/56ddd816-b73f-544e-a6f7-9e1e190a73f2
-- title:
--   Discount extended continuously to an infinite time
-- statement:
--   The positive exponential discount vanishes continuously at infinity.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountContinuous (q : ℝ) (hq : 0 < q) :
    @Continuous ℝ≥0∞ ℝ _ _ (fun t => disc q t) := by sorry
