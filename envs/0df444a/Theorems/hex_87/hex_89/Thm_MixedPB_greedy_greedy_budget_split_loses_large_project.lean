-- Prove2me | Theorems.hex_87.hex_89.Thm_MixedPB_greedy_greedy_budget_split_loses_large_project
-- name    : MixedPB.greedy_greedy_budget_split_loses_large_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:32:38.579332+00:00
-- url     : https://prove2.me/theorems/87895e41-c9ee-5c05-9276-4657f25c8803
-- title:
--   Splitting the budget between two Greedy stages can lose welfare
-- statement:
--   Splitting the budget between two exhaustive Greedy stages can lose a large project and lower welfare compared with Greedy alone.
--
--   There is a participatory budgeting instance $I$ with $n = 3$ voters, two projects $a, b$ and budget $B = 10$ with the following property. Consider the mixed rule $[\mathrm{Greedy}, \mathrm{Greedy}]$ with rule budgets $[B/2, B] = [5, 10]$, where both stages are standard (exhaustive) Greedy. Some outcome $P^*$ of this rule satisfies
--
--   $$
--   \mathrm{welfare}(P^*) < \mathrm{welfare}(Q) \quad \text{for every outcome } Q \text{ of standard Greedy with budget } 10.
--   $$
--
--   Here $P^*$ arises as follows: $T$ is a Greedy outcome with budget $5$ from $\emptyset$, and $P^*$ is a Greedy outcome with budget $10$ from $T$. Welfare is utilitarian welfare under cost satisfaction, $\sum_i c(A_i \cap S)$.
--
--   In the instance, project $a$ costs $6$ (more than half the budget) and is approved by two voters, while project $b$ costs $5$ and is approved by one voter. Pure Greedy selects $a$ (welfare $12$). The first stage with budget $5$ cannot afford $a$ and selects $b$. The second stage then cannot fit $a$ into the remaining budget, so the mixed outcome is $\{b\}$ (welfare $5$).
--
--   This illustrates the paper's remark that a project costing more than half the budget is unlikely to be selected by a mixed rule that splits the budget into two equal parts when the first component is exhaustive. Compare with the identity for an early-stopping first stage, `MixedPB.mixing_early_stopping_greedy_with_greedy_is_greedy`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix 'Effects of Splitting the Budget', paragraph 'Splitting the Budget Between Exhaustive Rules' (a project costing more than 50% of the budget is unlikely to be selected when the budget is split in two equal parts with an exhaustive first component)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem greedy_greedy_budget_split_loses_large_project : ∃ (I : Instance 3 (Fin 2)) (T Pstar : Finset (Fin 2)),
    I.budget = 10 ∧ IsGreedyOutcome I .standard 5 ∅ T ∧
      IsGreedyOutcome I .standard 10 T Pstar ∧
      ∀ Q, IsGreedyOutcome I .standard 10 ∅ Q → welfare I Pstar < welfare I Q := by sorry

end MixedPB
