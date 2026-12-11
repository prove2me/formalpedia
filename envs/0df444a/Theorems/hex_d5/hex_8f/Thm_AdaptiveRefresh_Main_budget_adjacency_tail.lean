-- Prove2me | Theorems.hex_d5.hex_8f.Thm_AdaptiveRefresh_Main_budget_adjacency_tail
-- name    : AdaptiveRefresh.Main.budget_adjacency_tail
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-10T19:51:42.363228+00:00
-- url     : https://prove2.me/theorems/d58f59f2-0d89-54bb-8b4c-e2a64d3dcd8c
-- title:
--   Adjacency error tail bound for budget refresh process
-- statement:
--   Auxiliary tail bound for Theorem 4.1: for every  \ge 0$ there exists  \ge \max(1, L)$ such that along the first (|G|+1)^2$ rounds of udgetRefreshRun, the probability that the normalized adjacency error operator norm exceeds $\eta \Delta_0 / 2$ is at most udgetFailureHalf m c / 2.
-- source:
--   Adaptive Sparsifier Revisited: Theorem 4.1 decomposition (Track 1 adjacency-error tail helper)

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
import Mathlib

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem budget_adjacency_tail (h : ℕ) (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∃ K : ℕ, max 1 L ≤ K ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → (∀ e ∈ G, e.weight = 1) →
      T ≤ (n+m+2)^h → Measurable S → G ≠ [] →
      budgetSamplingRate K m η (initialMaxDegree n G) < 1 →
      continuousTapeLaw {ω | ∃ i ≤ 8*(G.length+1)^2,
        opNorm (adjacencyError (budgetRefreshRun K m n G η T false S ω i)) >
          η * initialMaxDegree n G / 2} ≤ ENNReal.ofReal (budgetFailureHalf m c / 2) := by sorry

end AdaptiveRefresh.Main
