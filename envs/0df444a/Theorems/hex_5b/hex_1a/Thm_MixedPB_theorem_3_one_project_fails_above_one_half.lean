-- Prove2me | Theorems.hex_5b.hex_1a.Thm_MixedPB_theorem_3_one_project_fails_above_one_half
-- name    : MixedPB.theorem_3_one_project_fails_above_one_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:41:27.215858+00:00
-- url     : https://prove2.me/theorems/5b1ae59e-b20f-5241-b0b5-fedc6bf67c27
-- title:
--   Theorem 3 up to one project fails for every factor $\theta>1/2$
-- statement:
--   **Theorem 3, one-project version: no factor above $1/2$.**
--
--   Consider the rule that runs Greedy with budget $B_G\ge0$ from $\emptyset$, obtaining $P_0$, and then runs MES with cost satisfaction from $P_0$ using:
--
--   - Equal-Split payments $\pi$;
--   - a pre-allocation profile $b$ (Definition 7);
--   - the minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   For every $\theta>1/2$, it is **not** true that every outcome $P^*$ of this rule satisfies $\theta\,\alpha_E$-budget EJR+ up to one project. That is, there are an instance, a Greedy outcome, a profile and an MES outcome $P^*$, together with a nonempty group $N'$ and a project $q\notin P^*$ approved by all of $N'$, such that every $i\in N'$ has
--   $$
--   c(A_i\cap P^*)+c(q)\le\theta\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   Together with the positive result (factor $\gamma$ whenever $2\gamma\le1+\gamma\ln\gamma$, e.g. $0.317$), the best uniform one-project factor of this rule lies in $[0.317,\,1/2]$. The witnesses use large groups: for groups of size $g$ the construction rules out factors above $\frac{g+1}{2g}$.
--
--   **Update.** The factor $\frac12$ is achieved: [the rule satisfies $\frac12\alpha_E$-budget EJR+ up to one project](p2m:theorem/f7832587-bbb3-5d23-91a0-322debf7ecca), so $\frac12$ is the exact uniform constant.
--
--   **Formalization Note** The witness has $g=\lceil 1/(\theta-\tfrac12)\rceil+1$ voters, $B=g$, standard Greedy with $B_G=g/2$, and the following projects:
--
--   - each voter $i$ has a private project of cost $1/2$;
--   - all voters approve a common project $q$ of cost $g/2+1/2$.
--
--   Greedy buys the $g$ private projects. Equal-Split charges $1/2$ each, $\alpha=1/2$, $b_i=1/2$, and $\alpha_E=1$. MES cannot afford $q$ (its supporters hold $g/2$), so $P^*=P_0$ and every voter has $c(A_i\cap P^*)+c(q)=\frac{g+2}{2}\le\theta g$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_fails_above_one_half (θ : ℝ) (hθ : 1 / 2 < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (αE * θ) 1 Pstar) := by sorry

end MixedPB
