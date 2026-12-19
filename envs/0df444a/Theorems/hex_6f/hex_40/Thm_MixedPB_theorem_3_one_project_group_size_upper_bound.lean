-- Prove2me | Theorems.hex_6f.hex_40.Thm_MixedPB_theorem_3_one_project_group_size_upper_bound
-- name    : MixedPB.theorem_3_one_project_group_size_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:43:43.471397+00:00
-- url     : https://prove2.me/theorems/6f40dfd1-ae54-5b2a-b140-36a6daa053f0
-- title:
--   Theorem 3 up to one project: groups of size $g$ get no factor above $(g+1)/(2g)$
-- statement:
--   **Theorem 3, one project, groups of size at most $g$: no factor above $\frac{g+1}{2g}$.**
--
--   Consider the rule that runs Greedy with budget $B_G\ge0$ from $\emptyset$, obtaining $P_0$, and then runs MES with cost satisfaction from $P_0$ using:
--
--   - Equal-Split payments $\pi$;
--   - a pre-allocation profile $b$ (Definition 7);
--   - the minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $g\ge1$ and $\theta>\frac{g+1}{2g}$. Then it is **not** true that, for every outcome $P^*$, every nonempty group $N'$ with $|N'|\le g$, and every project $q\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)>\theta\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   Combined with the group-size guarantee (factor $\frac{2}{g+1}$ for groups of size $g$), the best one-project factor for groups of size at most $g$ lies between $\frac{2}{g+1}$ and $\frac{g+1}{2g}$. Both bounds equal $1$ for $g=1$. For $g=2$ they are $2/3$ and $3/4$, and they tend to $0$ and $1/2$ as $g\to\infty$; the uniform lower bound $0.317$ applies for every $g$.
--
--   **Update.** The bound is exact: [every group of size $g$ gets the factor $\frac{g+1}{2g}$](p2m:theorem/aa160f2d-017a-5531-b61e-e823da171805).
--
--   **Formalization Note** The witness has $g$ voters, $B=g$, standard Greedy with $B_G=g/2$, private projects of cost $1/2$, and a common project of cost $g/2+\delta$, where $\delta=\theta g-\frac{g+1}2>0$. The violating group is the whole electorate.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_group_size_upper_bound (g : ℕ) (hg : 1 ≤ g) (θ : ℝ) (hθ : ((g : ℝ) + 1) / (2 * g) < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ g)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) := by sorry

end MixedPB
