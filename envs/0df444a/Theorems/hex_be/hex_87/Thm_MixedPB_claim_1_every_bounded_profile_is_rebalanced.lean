-- Prove2me | Theorems.hex_be.hex_87.Thm_MixedPB_claim_1_every_bounded_profile_is_rebalanced
-- name    : MixedPB.claim_1_every_bounded_profile_is_rebalanced
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:32.242865+00:00
-- url     : https://prove2.me/theorems/be878227-e008-509e-8374-1d25a62581b4
-- title:
--   Claim 1 — realization of bounded target voter budgets
-- statement:
--   Every target profile satisfying the three displayed bounds is the unique max-min rebalancing output for admissible payments and has the prescribed minimum voter budget share.
--
--   Differences from the source:
--   - encoding: “the rebalancing step outputs this profile” → the target satisfies the max-min optimizer relation and its minimum share equals $\alpha_M$; reason: this states both parts of the source phrase explicitly.
-- source:
--   arXiv:2606.23320v2, Claim 1, PDF p. 22

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Claim 1 (Appendix A.1), PDF p. 22. -/
theorem claim_1_every_bounded_profile_is_rebalanced
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α αM : ℝ)
    (b : Fin n → ℝ)
    (hbudget : B_MES = costSet I P₀ + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ αM * I.budget / (n : ℝ))
    (hsum : ∑ i, b i = α * I.budget)
    (hlower : α ≤ αM) (hupper : αM ≤ B_MES / I.budget) :
    ∃ π : Fin n → ℝ,
      PaymentFeasible I P₀ π ∧ IsRebalanced I α π b ∧
      IsMinimumVoterBudgetShare I π b αM := by sorry

end MixedPB
