-- Prove2me | Theorems.hex_60.hex_77.Thm_Noba2021_Bridges_discountedCashLowerUnit
-- name    : Noba2021.Bridges.discountedCashLowerUnit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:30:34.261808+00:00
-- url     : https://prove2.me/theorems/60774ec8-4e5e-5e3c-a84b-5196b57a508a
-- title:
--   Discounted regulator cash dominates its first-unit payments
-- statement:
--   The minimum discount over the first unit times cumulative cash is a lower bound for all discounted payments.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_2e.hex_26.Thm_Noba2021_Bridges_cashHorizonNegativeNull
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCashLowerUnit (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) :
    ENNReal.ofReal (Real.exp (-max 0 q)) * ENNReal.ofReal (A 1) ≤ discountedIntegral q A := by sorry
