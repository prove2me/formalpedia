-- Prove2me | Theorems.hex_5e.hex_e9.Thm_MixedPB_rebalanced_budget_lower_bound
-- name    : MixedPB.rebalanced_budget_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:54:46.690866+00:00
-- url     : https://prove2.me/theorems/5ee91fdf-e389-58b2-a02c-5682e4f135a4
-- title:
--   Rebalanced budgets: b_i ≥ αB/n − π_i
-- statement:
--   A lower bound on the voter budgets produced by a **pre-allocation method** (Definition 7).
--
--   Let $I$ be a participatory budgeting instance with budget $B>0$ and $n\ge1$ voters, let $P_0$ be the pre-selected projects, and let $\alpha\ge 0$ be the MES budget share. Suppose $(\pi_i)_{i\in N}$ are feasible stage-(1) payments for $P_0$: nonnegative, with $\sum_i\pi_i\le c(P_0)$. Suppose further that $(b_i)_{i\in N}$ is the stage-(2) rebalanced budget profile, that is, a nonnegative profile with $\sum_i b_i=\alpha B$ that maximizes the minimum endowment $\min_i(\pi_i+b_i)$. Then for every voter $i$,
--
--   $$
--   b_i\ \ge\ \frac{\alpha B}{n}-\pi_i\ \ge\ \frac{\alpha B}{n}-c(P_0).
--   $$
--
--   Rebalancing therefore never leaves a voter worse off than the equal share $\alpha B/n$ minus what that voter was charged for the pre-selected projects. In particular, as the MES budget share grows (for example under MES with budget increase, Appendix D), every voter's budget grows without bound.
--
--   **Formalization Note** The pre-allocation is the predicate `IsPreallocationProfile`. It covers every pre-allocation method of Section 4, since they differ only in the stage-(1) payments $\pi$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 4, Definition 7 (PDF p. 7): stage (2) rebalancing maximizing the minimum endowment min_i(pi_i + b_i) subject to sum b_i = alpha B

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

theorem rebalanced_budget_lower_bound {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α : ℝ) (π b : Fin n → ℝ)
    (h : IsPreallocationProfile I P₀ α π b) :
    ∀ i, α * I.budget / n - π i ≤ b i ∧ α * I.budget / n - costSet I P₀ ≤ b i := by sorry

end MixedPB
