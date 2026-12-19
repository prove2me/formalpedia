-- Prove2me | Theorems.hex_67.hex_0e.Thm_MixedPB_value_greedy_approval_not_budget_monotone
-- name    : MixedPB.value_greedy_approval_not_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:25:02.851983+00:00
-- url     : https://prove2.me/theorems/670e0612-a8f1-5777-af54-d1b9a43bfa75
-- title:
--   Value-Greedy (approval satisfaction) is not budget-monotone
-- statement:
--   Value-Greedy (Section 7.2) with approval satisfaction $\mu\equiv1$ is not budget-monotone: raising the budget can remove a project selected under the smaller budget, for every tie-breaking.
--
--   There are an instance $I$ with two projects, budgets $B_1\le B_2$, and an outcome $T$ of Value-Greedy for $\mu\equiv1$ with budget $B_1$, started from $\emptyset$, with the following properties.
--   1. Value-Greedy with budget $B_2$ has an outcome.
--   2. No outcome $U$ for budget $B_2$ satisfies $T\subseteq U$.
--
--   Value-Greedy ranks projects by value for money $v(p)=|N_p|\,\mu(p)/c(p)$. When the budget grows, a project with higher value for money becomes affordable, is bought first, and crowds out the project chosen under the smaller budget. For $\mu=c$, Value-Greedy is standard Greedy, which is likewise not budget-monotone (`standard_greedy_not_budget_monotone`).
--
--   **Formalization Note** The witness has $3$ voters and projects $y$ (cost $3$, approved by all, value $1$) and $x$ (cost $6/5$, approved by voter $1$, value $5/6$), with $B_1=6/5$ and $B_2=3$. The outcome is $\{x\}$ at $B_1$, and every outcome is $\{y\}$ at $B_2$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (Greedy for general satisfaction functions, value for money); companion of standard_greedy_not_budget_monotone.

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem value_greedy_approval_not_budget_monotone : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsValueGreedyOutcome I (fun _ => 1) B₁ ∅ T ∧
      (∃ U, IsValueGreedyOutcome I (fun _ => 1) B₂ ∅ U) ∧
      ∀ U, IsValueGreedyOutcome I (fun _ => 1) B₂ ∅ U → ¬ T ⊆ U := by sorry

end MixedPB
