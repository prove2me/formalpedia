-- Prove2me | Theorems.hex_9e.hex_05.Thm_MixedPB_rebalancing_full_equalization
-- name    : MixedPB.rebalancing_full_equalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:56:38.275706+00:00
-- url     : https://prove2.me/theorems/9e05258d-73b7-5e62-9942-3576b9ba7e85
-- title:
--   Rebalancing fully equalizes endowments when the budget suffices
-- statement:
--   When the available budget suffices to fill every voter up to the average endowment, rebalancing equalizes all endowments.
--
--   Let $I$ be a participatory-budgeting instance with total budget $B>0$ and $n\ge 1$ voters. Let $\alpha\ge 0$, let $(\pi_i)_{i\in N}$ be real voter payments, and write $\Pi=\sum_{j\in N}\pi_j$. Assume that no payment exceeds the average total endowment:
--   $$
--   n\,\pi_i\le \Pi+\alpha B\qquad\text{for all } i\in N .
--   $$
--   If $(b_i)_{i\in N}$ is a rebalanced budget profile (Definition 7), then:
--
--   1. every voter ends with the same endowment, namely
--   $$
--   b_i=\frac{\Pi+\alpha B}{n}-\pi_i\qquad\text{for all } i\in N;
--   $$
--   2. the minimum voter budget share (Definition 9) equals $\dfrac{\Pi+\alpha B}{B}$.
--
--   In particular, if moreover $\Pi=c(P_0)$, as for Equal-Split and Value-Based payments when $P_0$ is fully paid, then the minimum voter budget share attains the upper bound $\frac{B_{MES}}{B}=\frac{c(P_0)+\alpha B}{B}$ from Observation 2.
--
--   **Formalization Note** Uses `IsRebalanced` (Def. 7) and `IsMinimumVoterBudgetShare` (Def. 9, normalized by $B$) from the platform definitions.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition 7 (rebalancing), Definition 9 (minimum voter budget share), and the upper bound alpha^M <= B_MES/B of Observation 2 (proof in Appendix A); arXiv 2606.23320v2

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem rebalancing_full_equalization {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π b : Fin n → ℝ)
    (hrich : ∀ i, (n : ℝ) * π i ≤ ∑ j, π j + α * I.budget)
    (hb : IsRebalanced I α π b) :
    (∀ i, b i = (∑ j, π j + α * I.budget) / n - π i) ∧
      IsMinimumVoterBudgetShare I π b ((∑ j, π j + α * I.budget) / I.budget) := by sorry

end MixedPB
