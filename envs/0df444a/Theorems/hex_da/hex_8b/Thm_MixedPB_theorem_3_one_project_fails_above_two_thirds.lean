-- Prove2me | Theorems.hex_da.hex_8b.Thm_MixedPB_theorem_3_one_project_fails_above_two_thirds
-- name    : MixedPB.theorem_3_one_project_fails_above_two_thirds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:16:34.932701+00:00
-- url     : https://prove2.me/theorems/da8badbc-9398-5f68-ac6f-d29cf4a6e668
-- title:
--   Theorem 3 up to one project fails for every factor $\theta>2/3$
-- statement:
--   **Theorem 3, one-project version: no factor above $2/3$.**
--
--   Consider the rule that runs Greedy with budget $B_G\ge0$ from $\emptyset$, obtaining $P_0$, and then runs MES with cost satisfaction from $P_0$ using:
--
--   - Equal-Split payments $\pi$;
--   - a pre-allocation profile $b$ (Definition 7);
--   - the minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   For every $\theta>2/3$, it is **not** true that every outcome $P^*$ of this rule satisfies $\theta\,\alpha_E$-budget EJR+ up to one project. That is, there are an instance, a Greedy outcome, a profile and an MES outcome $P^*$ with a nonempty group $N'$ and a project $q\notin P^*$ approved by all of $N'$ such that every $i\in N'$ has
--   $$
--   c(A_i\cap P^*)+c(q)\le\theta\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   This witness uses a group of three voters. For larger groups the bound improves: the one-project guarantee fails for every factor above $1/2$ (theorem `MixedPB.theorem_3_one_project_fails_above_one_half`), so the best uniform factor lies in $[0.317,\,1/2]$. The source's Theorem 3 concerns EJR+ up to two projects at factor $1$.
--
--   **Formalization Note** The witness uses standard Greedy and four voters with budget $B=4$:
--
--   - voter $0$ approves $\{r,q\}$, voters $1,2$ approve $\{p,q\}$, and voter $3$ approves nothing;
--   - the costs are $c(r)=1$ and $c(p)=c(q)=1+\delta$ with $\delta=\min\bigl(\tfrac12,\tfrac{3\theta-2}{2}\bigr)$;
--   - $B_G=1$ and $\alpha=3/4$, so $\alpha_E=1$.
--
--   MES breaks the tie between $p$ and $q$ (both at rate $1/2$) towards $p$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_fails_above_two_thirds (θ : ℝ) (hθ : 2 / 3 < θ) :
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
