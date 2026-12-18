-- Prove2me | Theorems.hex_aa.hex_0d.Thm_MixedPB_min_share_bounds
-- name    : MixedPB.min_share_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:32:13.914766+00:00
-- url     : https://prove2.me/theorems/aa0ddf34-d643-52ba-b858-5372ed2e9ea4
-- title:
--   Observation 2: alpha <= alpha_M <= B_MES / B
-- statement:
--   **Bounds on the minimum voter budget share (Observation 2).**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, budget $B>0$, pre-selected projects $P_0$, an available MES share $\alpha\ge0$, and an MES budget $B_{\text{MES}}$ with
--
--   $$
--   \alpha B+c(P_0)\le B_{\text{MES}}
--   $$
--
--   (in the paper, $\alpha B=B_{\text{MES}}-c(P_0)$).
--
--   Let $M$ be any pre-allocation method (Definition 7). Its stage-1 payments $(\pi_i)_{i\in N}$ satisfy $\pi_i\ge0$ and $\sum_i\pi_i\le c(P_0)$. Its rebalanced MES budgets $(b_i)_{i\in N}$ are nonnegative, sum to $\alpha B$, and maximize $\min_i(\pi_i+b_i)$. Then the minimum voter budget share $\alpha_M = n\min_i(\pi_i+b_i)/B$ (Definition 9) satisfies
--
--   $$
--   \alpha\ \le\ \alpha_M\ \le\ \frac{B_{\text{MES}}}{B}.
--   $$
--
--   Every pre-allocation method therefore guarantees at least the plain fair share $\alpha B/n$ of the available budget to each voter, and no method can guarantee more than an equal split of the whole MES budget.
--
--   **Formalization Note** Uses `PaymentFeasible`, `IsRebalanced`, and `IsMinimumVoterBudgetShare` from the platform definitions. The budget relation is stated as an inequality, which includes the paper's equality.
-- source:
--   arXiv:2606.23320v2, Appendix A.1, Observation 2 and its proof; Definitions 7 and 9

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Observation 2: for any pre-allocation method (any feasible stage-1 payments followed by the
rebalancing step), the minimum voter budget share lies between the available share `α` and
`B_MES / B`, provided `α B + c(P₀) ≤ B_MES` (in the paper `α B = B_MES - c(P₀)`). -/
theorem min_share_bounds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α B_MES : ℝ) (P₀ : Finset P) (hα : 0 ≤ α)
    (hαB : α * I.budget + costSet I P₀ ≤ B_MES)
    (π b : Fin n → ℝ) (hπ : PaymentFeasible I P₀ π) (hb : IsRebalanced I α π b)
    (αM : ℝ) (h : IsMinimumVoterBudgetShare I π b αM) :
    α ≤ αM ∧ αM ≤ B_MES / I.budget := by sorry

end MixedPB
