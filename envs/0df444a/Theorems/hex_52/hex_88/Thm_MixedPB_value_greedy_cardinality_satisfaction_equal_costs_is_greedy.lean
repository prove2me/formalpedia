-- Prove2me | Theorems.hex_52.hex_88.Thm_MixedPB_value_greedy_cardinality_satisfaction_equal_costs_is_greedy
-- name    : MixedPB.value_greedy_cardinality_satisfaction_equal_costs_is_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:12:09.550486+00:00
-- url     : https://prove2.me/theorems/52888c09-16d6-55c4-a187-533ff6b95b87
-- title:
--   Equal costs: Value-Greedy with cardinality satisfaction is Greedy
-- statement:
--   Let $I=(N,P,(A_i)_{i\in N},c,B)$ be a participatory budgeting instance with $n$ voters in which **all projects have the same cost** $c>0$ (for example, approval-based multiwinner voting, where every project costs $1$). Consider the generalized Greedy rule of Section 7.2 run with the **cardinality satisfaction function** $\mu\equiv 1$: starting from a pre-selected set $P_0$ with budget $B$, it repeatedly adds an affordable project of maximum value for money
--   $$
--   v(p)=\frac{|N_p|\,\mu(p)}{c(p)}=\frac{|N_p|}{c},
--   $$
--   until no project is affordable. Then, for all $P_0,P^*\subseteq P$,
--   $$
--   P^* \text{ is an outcome of Value-Greedy with } \mu\equiv 1 \text{ from } P_0 \iff P^* \text{ is an outcome of standard Greedy from } P_0 ,
--   $$
--   including every possible tie-breaking.
--
--   When all costs coincide, maximizing value for money under cardinality satisfaction is the same as maximizing the number of supporters, so the two rules make exactly the same choices at every step. Together with the analogous statement for cost satisfaction, this shows that on equal-cost instances the choice of satisfaction function does not affect Greedy.
--
--   **Formalization Note** The common cost is a parameter `c` with `I.cost p = c` for all `p`; positivity of `c` follows from positivity of costs in the instance. Outcomes are the run relations `IsValueGreedyOutcome I (fun _ => 1) B P₀ Pstar` and `IsGreedyOutcome I .standard B P₀ Pstar`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (general satisfaction functions; cardinality satisfaction; value for money v(p)=|N_p|mu(p)/c(p)) and Section 7.1 (multiwinner = unit costs); Greedy as in Section 2.

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

namespace MixedPB

theorem value_greedy_cardinality_satisfaction_equal_costs_is_greedy {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (c : ℝ) (hc : ∀ p, I.cost p = c) (B : ℝ) (P₀ Pstar : Finset P) :
    IsValueGreedyOutcome I (fun _ => 1) B P₀ Pstar ↔ IsGreedyOutcome I .standard B P₀ Pstar := by sorry

end MixedPB
