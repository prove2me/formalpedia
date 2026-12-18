-- Prove2me | Theorems.hex_bc.hex_79.Thm_MixedPB_theorem_3_fails_above_fifteen_sixteenths
-- name    : MixedPB.theorem_3_fails_above_fifteen_sixteenths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:39:42.468164+00:00
-- url     : https://prove2.me/theorems/bc79ae50-d30f-53cf-8f23-c34dabc674b8
-- title:
--   Theorem 3 fails for every factor $\theta > 15/16$
-- statement:
--   Theorem 3 of the source fails robustly: lowering the guarantee level by any factor $\theta>15/16$ does not rescue it.
--
--   For every real number $\theta>15/16$, the following assertion is **false**. For every instance with budget $B$, run Greedy with budget $B_G$ from the empty set to obtain $P_0$. Charge Equal-Split payments $\pi$ for $P_0$. Rebalance to a voter-budget profile $b$ of total $B_{\mathrm{MES}}-c(P_0)$ with minimum voter budget share $\alpha_{\text{Equal-Split}}$. Run MES with cost satisfaction from $P_0$ with budgets $b$ under any tie-breaking, possibly followed by further rules. The assertion is that the final outcome $P^*$ always satisfies
--   $$\theta\,\alpha_{\text{Equal-Split}}\text{-budget EJR+ up to any two projects,}$$
--   i.e. for every nonempty $N'$ and every two projects $Q\subseteq\bigcap_{i\in N'}A_i\setminus P^*$ some $i\in N'$ has
--   $$c(A_i\cap P^*)+c(Q)>\theta\,\alpha_{\text{Equal-Split}}\,\frac{|N'|B}{n}.$$
--
--   The case $\theta=1$ is Theorem 3 itself. The result shows that its failure is not an artifact of the strict inequality at the boundary.
--
--   **Formalization Note** The conclusion is the negation of the universally quantified statement of `MixedPB.theorem_3_greedy_equal_split_ejr_plus_two` with `αE` replaced by `θ * αE`. As in that theorem, `P` ranges over `Type`.
-- source:
--   arXiv:2606.23320v2, Theorem 3 (p. 12) and its proof (p. 23); robustness of the counterexample

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

/-- Theorem 3 of PDF p. 12 fails for every guarantee level above `(15/16) α_Equal-Split`:
for each `θ > 15/16` there is a Greedy + MES_Equal-Split execution whose outcome violates
`θ α_Equal-Split`-budget EJR+ up to any two projects. -/
theorem theorem_3_fails_above_fifteen_sixteenths (θ : ℝ) (hθ : 15 / 16 < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
      (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
      (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
        (B_G :: B_MES :: laterBudgets) ∅ final)
      (hgreedyRule : GreedyR I B_G ∅ = pre)
      (hgreedy : IsGreedyOutcome I .standard B_G ∅ pre)
      (hmesRule : MESR I B_MES pre = mesOut)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre
        ((B_MES - costSet I pre) / I.budget) π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b mesOut),
      EJRPlusK I (θ * αE) 2 final) := by sorry

end MixedPB
