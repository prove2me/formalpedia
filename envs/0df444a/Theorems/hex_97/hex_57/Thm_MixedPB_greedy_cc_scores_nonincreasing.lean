-- Prove2me | Theorems.hex_97.hex_57.Thm_MixedPB_greedy_cc_scores_nonincreasing
-- name    : MixedPB.greedy_cc_scores_nonincreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:15:10.897566+00:00
-- url     : https://prove2.me/theorems/97579f22-09f1-5202-80a1-a62f33f9e01e
-- title:
--   GreedyCC scores are non-increasing along a run
-- statement:
--   Greedy Chamberlin–Courant (GreedyCC) scores a project $q$, given the current partial outcome $S$, by the number of its supporters who are still unrepresented, per unit cost:
--
--   $$
--   \operatorname{sc}_S(q) = \frac{\bigl|\{\, i \in N_q : A_i \cap S = \emptyset \,\}\bigr|}{c(q)} .
--   $$
--
--   Let $B$ be a budget. Two monotonicity facts hold:
--
--   1. **Scores only decrease as the outcome grows.** If $S \subseteq T$, then $\operatorname{sc}_T(q) \le \operatorname{sc}_S(q)$ for every project $q$.
--   2. **The scores of the selected projects are non-increasing.** Let $p$ be affordable at $S$ (that is, $p\notin S$ and $c(S)+c(p)\le B$) and of maximum score among the projects affordable at $S$. Then every project $q$ affordable at $S\cup\{p\}$ satisfies
--   $$
--   \operatorname{sc}_{S\cup\{p\}}(q) \le \operatorname{sc}_S(p).
--   $$
--   In particular, along any run of GreedyCC the score of each selected project is at most the score of the previously selected one.
--
--   These are the basic monotonicity properties of the greedy coverage procedure. They underlie its approximation guarantees for coverage, and they make precise the remark that GreedyCC gives no weight to projects whose supporters are already represented.
--
--   **Formalization Note** `greedyCCScore` is the platform definition from `Definitions.Def_MixedPB_GreedyCC`; no hypothesis on $B$ is needed.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant paragraph: select the project maximizing |{i in N_p : A_i cap P' = empty}|/c(p)) and Section 6.4 remark on GreedyCC ignoring represented voters

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

open MixedPB

namespace MixedPB

theorem greedy_cc_scores_nonincreasing {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) (B : ℝ) :
    (∀ (S T : Finset P) (q : P), S ⊆ T → greedyCCScore I T q ≤ greedyCCScore I S q) ∧
    (∀ (S : Finset P) (p q : P), AffordableAt I B S p →
      (∀ r, AffordableAt I B S r → greedyCCScore I S r ≤ greedyCCScore I S p) →
      AffordableAt I B (insert p S) q →
      greedyCCScore I (insert p S) q ≤ greedyCCScore I S p) := by sorry

end MixedPB
