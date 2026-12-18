-- Prove2me | Theorems.hex_c4.hex_4b.Thm_MixedPB_claim_1_profile_induced
-- name    : MixedPB.claim_1_profile_induced
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:44:10.500145+00:00
-- url     : https://prove2.me/theorems/c44b4fbc-4027-51ef-a04a-eb3367144874
-- title:
--   Claim 1: every reasonable MES budget profile is induced by rebalancing
-- statement:
--   **Every reasonable MES budget profile is induced by some pre-allocation (Claim 1).**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$ and budget $B>0$, pre-selected projects $P_0$, an MES budget $B_{\text{MES}}$, and the available MES share $\alpha$ with $\alpha B=B_{\text{MES}}-c(P_0)$. Let $(b_i)_{i\in N}$ be a target MES budget profile and $\alpha_M$ a target minimum voter budget share such that
--
--   1. $0\le b_i\le \alpha_M B/n$ for every voter $i$;
--   2. $\sum_{i\in N}b_i=\alpha B$;
--   3. $\alpha\le\alpha_M\le B_{\text{MES}}/B$.
--
--   Then there are stage-1 payments $(\pi_i)_{i\in N}$ with $\pi_i\ge0$ and $\sum_i\pi_i\le c(P_0)$ such that the rebalancing step of Definition 7 outputs $b$, i.e. $b$ maximizes
--
--   $$
--   \min_{i\in N}(\pi_i+b_i)
--   $$
--
--   among all nonnegative profiles summing to $\alpha B$. Moreover, the resulting minimum voter budget share (Definition 9) is exactly $\alpha_M$.
--
--   This motivates why all pre-allocation methods share the same rebalancing step: by choosing the stage-1 payments appropriately, the rebalancing step can produce any "reasonable" budget profile. (If some $b_i>\alpha_M B/n$, budget could be moved from voter $i$ to others to raise the minimum.)
--
--   **Formalization Note** Uses `PaymentFeasible`, `IsRebalanced`, and `IsMinimumVoterBudgetShare` from the platform definitions. The hypothesis $\alpha\le\alpha_M$ from the source is kept, although it follows from 1 and 2.
-- source:
--   arXiv:2606.23320v2, Appendix A.1, Claim 1 and its proof (referenced from Section 3 after Definition 7)

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Claim 1 (Appendix A.1): every target MES budget profile `b` with `0 ≤ b i ≤ αM B / n`,
`∑ b = α B`, and `α ≤ αM ≤ B_MES / B` is produced by the rebalancing step of Definition 7 for
some feasible stage-1 payments, and the resulting minimum voter budget share is `αM`. -/
theorem claim_1_profile_induced {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α αM B_MES : ℝ) (P₀ : Finset P)
    (hαB : α * I.budget = B_MES - costSet I P₀)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hbup : ∀ i, b i ≤ αM * I.budget / n)
    (hbsum : ∑ i, b i = α * I.budget)
    (hαM : α ≤ αM) (hαM' : αM ≤ B_MES / I.budget) :
    ∃ π : Fin n → ℝ, PaymentFeasible I P₀ π ∧ IsRebalanced I α π b ∧
      IsMinimumVoterBudgetShare I π b αM := by sorry

end MixedPB
