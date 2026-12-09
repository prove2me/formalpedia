-- Prove2me | Theorems.hex_b2.hex_fe.Thm_Noba2021_Bridges_cashCumulativeDominatedLimit
-- name    : Noba2021.Bridges.cashCumulativeDominatedLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:46:46.91693+00:00
-- url     : https://prove2.me/theorems/b2fe5c66-6d76-56cc-a74f-629e8a306f67
-- title:
--   Discounted path cash converges under dominated cumulative convergence
-- statement:
--   A finite dominating discounted cash path allows dominated convergence of the cumulative Laplace integrals.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashCumulativeDominatedLimit (A : ℝ≥0 → ℝ) (An : ℕ → ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hAn : ∀ n, Monotone (An n) ∧ 0 ≤ An n 0 ∧
      ∀ t, ContinuousWithinAt (An n) (Ici t) t)
    (hD : ∀ n t, An n t ≤ A t)
    (hT : ∀ t, Tendsto (fun n => An n t) atTop (𝓝 (A t)))
    (q : ℝ) (hq : 0 < q) (hF : discountedIntegral q A < ⊤) :
    Tendsto (fun n => discountedIntegral q (An n)) atTop (𝓝 (discountedIntegral q A)) := by sorry
