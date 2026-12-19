-- Prove2me | Theorems.hex_b9.hex_4f.Thm_MixedPB_theorem_3_fails_at_703_over_800
-- name    : MixedPB.theorem_3_fails_at_703_over_800
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:33.894723+00:00
-- url     : https://prove2.me/theorems/b94f247a-6266-5079-ad54-83acb3276bce
-- title:
--   Theorem 3 fails for every $\theta\ge 703/800$
-- statement:
--   **Theorem 3 fails for every guarantee level $\theta\,\alpha^{\mathrm{Equal\text{-}Split}}$ with $\theta\ge 703/800=0.87875$.**
--
--   Theorem 3 of the paper claims the following. Run Greedy (budget $B_G$, from $\emptyset$) to get $P_0$. Then run $\mathrm{MES}^{\mathrm{Equal\text{-}Split}}$ with available share $\alpha=(B_{MES}-c(P_0))/B$ and rebalanced budgets (Definition 7). The final outcome then satisfies $\alpha^{\mathrm{Equal\text{-}Split}}$-budget EJR+ up to any two projects, where $\alpha^{\mathrm{Equal\text{-}Split}}$ is the minimum voter budget share (Definition 9).
--
--   This statement says that for every $\theta\ge 703/800$ there is such an execution violating $\theta\,\alpha^{\mathrm{Equal\text{-}Split}}$-budget EJR+ up to any two projects (Definition 8). This improves the earlier bound $\theta>15/16$ ([MixedPB.theorem_3_fails_above_fifteen_sixteenths](p2m:theorem/bc79ae50-d30f-53cf-8f23-c34dabc674b8)).
--
--   The counterexample has $n=107$ voters, $B=B_{MES}=214$, $B_G=5.03$, and five projects:
--
--   1. $p_1,p_2$ of cost $1$, approved by voters $0,1,2,3$;
--   2. $F$ of cost $4.04$, approved by voters $0,4,5,6$;
--   3. $q$ of cost $0.99$, approved by voter $0$;
--   4. $E$ of cost $5.01$, approved by voters $1,2,3$.
--
--   Greedy selects $F$ and then $q$. Equal-Split charges voter $0$ the full water level $L=2$, and the minimum voter budget share is exactly $\alpha^{\mathrm{Equal\text{-}Split}}=Ln/B=1$. MES buys $E$ at rate $1/3$, after which $p_1,p_2$ are unaffordable.
--
--   The group $\{0,1,2,3\}$ with $Q=\{p_1,p_2\}$ has satisfactions $5.03,5.01,5.01,5.01$. Hence
--   $$
--   c(A_i\cap P^*)+c(Q)\le 7.03\le \theta\cdot 1\cdot\frac{4\cdot 214}{107}=8\theta .
--   $$
--   The mechanism is a group member who pays heavily for a low-support project that Greedy added after rejecting $p_1$.
--
--
--   **Update:** [a sharper counterexample](p2m:theorem/ee6ecafe-6a63-5223-a635-e30591ee74e5) shows the guarantee fails for every $\theta>1-\frac1{4k}$ (for $k=2$: every $\theta>\frac78$).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12), Definitions 7-9; improves MixedPB.theorem_3_fails_above_fifteen_sixteenths

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_fails_at_703_over_800 (θ : ℝ) (hθ : 703 / 800 ≤ θ) :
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
