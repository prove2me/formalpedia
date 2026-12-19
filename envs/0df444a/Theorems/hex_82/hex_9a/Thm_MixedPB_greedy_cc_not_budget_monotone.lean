-- Prove2me | Theorems.hex_82.hex_9a.Thm_MixedPB_greedy_cc_not_budget_monotone
-- name    : MixedPB.greedy_cc_not_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:23:58.848369+00:00
-- url     : https://prove2.me/theorems/829a17c8-a82a-53b1-987f-782ed8cb880b
-- title:
--   Greedy-CC is not budget-monotone
-- statement:
--   Greedy Chamberlin–Courant (Greedy-CC, Appendix E) is not budget-monotone: raising the budget can remove a project selected under the smaller budget, for every tie-breaking.
--
--   There are an instance $I$ with two projects, budgets $B_1\le B_2$, and a Greedy-CC outcome $T$ for budget $B_1$ (started from $\emptyset$) such that no Greedy-CC outcome $U$ for budget $B_2$ satisfies $T\subseteq U$.
--
--   Under the smaller budget, only a niche project is affordable, and Greedy-CC buys it. Under the larger budget, a project approved by everybody becomes affordable. It has a higher coverage-per-cost score, so Greedy-CC buys it first, and once all voters are represented, Greedy-CC stops. This complements the corresponding results for standard Greedy and Sequential Phragmén.
--
--   **Formalization Note** The witness has $3$ voters and projects $y$ (cost $3$, approved by all) and $x$ (cost $6/5$, approved by voter $1$), with $B_1=6/5$ and $B_2=3$. The outcome is $\{x\}$ at $B_1$, and every outcome is $\{y\}$ at $B_2$. The rule budget is the explicit argument of `IsGreedyCCOutcome`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant); companion of standard_greedy_not_budget_monotone.

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_not_budget_monotone : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsGreedyCCOutcome I B₁ ∅ T ∧
      ∀ U, IsGreedyCCOutcome I B₂ ∅ U → ¬ T ⊆ U := by sorry

end MixedPB
