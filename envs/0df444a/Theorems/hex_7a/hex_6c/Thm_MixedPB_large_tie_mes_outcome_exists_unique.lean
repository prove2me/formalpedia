-- Prove2me | Theorems.hex_7a.hex_6c.Thm_MixedPB_large_tie_mes_outcome_exists_unique
-- name    : MixedPB.large_tie_mes_outcome_exists_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:20.026172+00:00
-- url     : https://prove2.me/theorems/7a6cecb3-f10e-5e76-8bcf-ef3f215edc64
-- title:
--   MES with large-project tie-breaking has a unique outcome under distinct costs
-- statement:
--   Theorem 4 also uses MES "with tie-breaking in favor of large projects". At each step this rule selects, among the purchasable projects of minimum price $\rho$, one of maximum cost. This theorem shows that the tie-breaking rule makes MES deterministic as soon as all project costs are distinct.
--
--   Let $I$ be an instance in which distinct projects have distinct costs. Let $\mu>0$ be a satisfaction function, $P_0$ a pre-selected set and $(b_i)$ nonnegative initial voter budgets. Then there is **exactly one** set $P^*$ such that
--
--   1. $P^*$ is the outcome of a terminating run of MES with large-project tie-breaking, started from $P_0$ with budgets $(b_i)$, and
--   2. $P^*$ is an outcome of MES started from $P_0$ with budgets $(b_i)$.
--
--   So, under distinct costs, the MES stage used in the counterexamples of Theorem 4 produces a unique, well-defined outcome.
--
--   **Formalization Note** The large-project variant is `IsLargeTieMESOutcome`, whose steps satisfy `MESSelectsLarge` (minimum least rate, then maximum cost). MES outcomes are `IsMESOutcome`. Existence, and the inclusion of large-tie outcomes among MES outcomes, are imported from `large_tie_mes_outcome_exists`. Distinct costs are `Function.Injective I.cost`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 4 (MES with tie-breaking in favor of large projects) and Section 2 (MES).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem large_tie_mes_outcome_exists_unique {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (hinj : Function.Injective I.cost)
    (P₀ : Finset P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃! Pstar, IsLargeTieMESOutcome I μ P₀ b Pstar ∧ IsMESOutcome I μ P₀ b Pstar := by sorry

end MixedPB
