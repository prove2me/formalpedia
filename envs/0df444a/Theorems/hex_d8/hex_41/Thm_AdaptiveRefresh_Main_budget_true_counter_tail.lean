-- Prove2me | Theorems.hex_d8.hex_41.Thm_AdaptiveRefresh_Main_budget_true_counter_tail
-- name    : AdaptiveRefresh.Main.budget_true_counter_tail
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-10T19:51:42.092884+00:00
-- url     : https://prove2.me/theorems/d84166cf-ec29-5676-bc6b-0e09367999e0
-- title:
--   True counter tail bound for budget refresh process
-- statement:
--   Auxiliary tail bound for Theorem 4.1: there exists  \ge 2$ such that along the first (|G|+1)^2$ rounds of the confidence-parameterized adaptive refresh process udgetRefreshRun, the probability that any vertex true counter exceeds \Delta_0 \log \max(2,m)$ is at most udgetFailureHalf m c / 4.
-- source:
--   Adaptive Sparsifier Revisited: Theorem 4.1 decomposition (Track 1 true-counter tail helper)

import Mathlib
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem budget_true_counter_tail (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 2 ≤ B ∧
    ∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      1 ≤ K → 0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → Measurable S → G ≠ [] →
      budgetSamplingRate K m η (initialMaxDegree n G) < 1 →
      continuousTapeLaw {ω | ∃ i ≤ 8*(G.length+1)^2, ∃ v,
        (budgetRefreshRun K m n G η T false S ω i).trueCounter v >
          (B-2)*initialMaxDegree n G*Real.log ((max 2 m : ℕ) : ℝ)} ≤
            ENNReal.ofReal (budgetFailureHalf m c / 4) := by sorry

end AdaptiveRefresh.Main
