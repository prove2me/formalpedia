-- Prove2me | Theorems.hex_9e.hex_52.Thm_MixedPB_mes_run_cost_equals_spending
-- name    : MixedPB.mes_run_cost_equals_spending
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:55:05.359668+00:00
-- url     : https://prove2.me/theorems/9e5209c5-760a-510d-af28-b5febc86daa1
-- title:
--   MES budget accounting: selected cost equals voter spending, so MES outcomes are feasible
-- statement:
--   This is the budget-accounting identity of the **Method of Equal Shares** (MES) for an arbitrary common satisfaction function $\mu$.
--
--   Consider MES run from a state $s$ (selected set $S$, voter budgets $b_i$) to a state $u$ (selected set $U$, remaining budgets $r_i$). Every MES step buys an unselected project $p$ and charges each supporter $\min(b_i,\rho\,\mu(p))$, where $\rho$ is the selected rate. Then:
--
--   1. the cost of the selected set grows by exactly the amount the voters spent,
--   $$c(U)=c(S)+\sum_{i\in N}\bigl(b_i-r_i\bigr);$$
--   2. if all budgets are nonnegative at $s$, they stay nonnegative, $r_i\ge 0$ for all $i$.
--
--   As a consequence, every MES outcome $Q$ started from a pre-selected set $P_0$ with nonnegative initial budgets $b$ satisfies
--   $$c(Q)\le c(P_0)+\sum_{i\in N}b_i .$$
--   In particular, MES with equal budgets $B/n$ started from the empty set is feasible, $c(Q)\le B$, and in a mixed rule an MES stage started from $P_0$ with total voter budget $B_{\mathrm{MES}}-c(P_0)$ respects its rule budget.
--
--   **Formalization Note** Runs are `MESRun I μ s u`, and outcomes are `IsMESOutcome I μ P₀ b Q` (Section 2 of the source). No sign assumption on $\mu$ is needed, because a step charges $\min(b_i,\rho\mu(p))$ and the chosen rate certifies that these charges sum to $c(p)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Method of Equal Shares) and Section 4 (MES in the mixed rules framework, with pre-selected projects and initial voter budgets).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_run_cost_equals_spending {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) :
    (∀ s u : MESState n P, MESRun I μ s u →
      costSet I u.chosen = costSet I s.chosen + ∑ i, (s.remaining i - u.remaining i) ∧
      ((∀ i, 0 ≤ s.remaining i) → ∀ i, 0 ≤ u.remaining i)) ∧
    (∀ (P₀ : Finset P) (b : Fin n → ℝ) (Q : Finset P), (∀ i, 0 ≤ b i) →
      IsMESOutcome I μ P₀ b Q → costSet I Q ≤ costSet I P₀ + ∑ i, b i) := by sorry

end MixedPB
