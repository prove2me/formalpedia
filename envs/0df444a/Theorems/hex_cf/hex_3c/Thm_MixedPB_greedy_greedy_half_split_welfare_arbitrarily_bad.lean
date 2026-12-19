-- Prove2me | Theorems.hex_cf.hex_3c.Thm_MixedPB_greedy_greedy_half_split_welfare_arbitrarily_bad
-- name    : MixedPB.greedy_greedy_half_split_welfare_arbitrarily_bad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:43:01.905686+00:00
-- url     : https://prove2.me/theorems/cf3c74c3-db2f-568c-8485-787945795771
-- title:
--   Half budget split between Greedy stages: welfare arbitrarily bad
-- statement:
--   Splitting the budget in half between two standard Greedy stages can lose an arbitrarily large fraction of the welfare of Greedy.
--
--   For every $\varepsilon > 0$ there is a participatory budgeting instance $I$, with budget $B$ and two projects, with the following property. Consider the mixed rule $[\mathrm{Greedy}, \mathrm{Greedy}]$ with rule budgets $[B/2, B]$, both stages being standard (exhaustive) Greedy. It has an outcome $P^*$ such that
--   $$
--   \mathrm{welfare}(P^*) < \varepsilon \cdot \mathrm{welfare}(Q) \quad \text{for every outcome } Q \text{ of standard Greedy with budget } B \text{ from } \emptyset.
--   $$
--   Here $P^*$ arises from a first-stage outcome $T \in \mathrm{Greedy}(B/2, \emptyset)$ followed by $P^* \in \mathrm{Greedy}(B, T)$. Welfare is utilitarian welfare under cost satisfaction, $\sum_i c(A_i \cap S)$.
--
--   The construction has $B = 2$ and $s$ voters approving a project $a$ of cost $2$, where $s$ is large in terms of $1/\varepsilon$. One further voter approves a project $b$ of cost $1$. Greedy selects $a$, with welfare $2s$. The first mixed stage cannot afford $a$ and takes $b$, after which $a$ no longer fits, so the mixed outcome has welfare $1$.
--
--   This quantifies the paper's warning that a project costing more than $50\%$ of the budget is unlikely to be selected by a mixed rule that splits the budget into two equal parts when the first component is exhaustive. With an early-stopping first component the outcome is exactly Greedy's (`MixedPB.mixing_early_stopping_greedy_with_greedy_is_greedy`).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix 'Effects of Splitting the Budget', paragraph 'Splitting the Budget Between Exhaustive Rules' (a project costing more than 50% of the budget is unlikely to be selected when the budget is split in two equal parts)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem greedy_greedy_half_split_welfare_arbitrarily_bad (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (I : Instance n (Fin 2)) (T Pstar : Finset (Fin 2)),
      IsGreedyOutcome I .standard (I.budget / 2) ∅ T ∧
      IsGreedyOutcome I .standard I.budget T Pstar ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q → welfare I Pstar < ε * welfare I Q := by sorry

end MixedPB
