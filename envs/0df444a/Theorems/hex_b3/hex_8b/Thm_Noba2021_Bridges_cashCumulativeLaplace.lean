-- Prove2me | Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
-- name    : Noba2021.Bridges.cashCumulativeLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:40:05.632176+00:00
-- url     : https://prove2.me/theorems/b38b6095-d650-51e3-8554-1bd7aa9d3c96
-- title:
--   Discounted Stieltjes cash as a cumulative Laplace integral
-- statement:
--   Tonelli expresses each discounted Stieltjes payment by the exponential time integral of cumulative cash.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashCumulativeLaplace (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 < q) :
    discountedIntegral q A =
      ∫⁻ u in Ici (0:ℝ), ENNReal.ofReal (q*Real.exp (-q*u)) *
        ENNReal.ofReal (A u.toNNReal) ∂volume := by sorry
