-- Prove2me | Theorems.hex_aa.hex_16.Thm_MixedPB_theorem_3_one_project_exact_group_factor
-- name    : MixedPB.theorem_3_one_project_exact_group_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:11:54.260724+00:00
-- url     : https://prove2.me/theorems/aa160f2d-017a-5531-b61e-e823da171805
-- title:
--   Theorem 3 up to one project: exact factor $\frac{g+1}{2g}$ for groups of size $g$ (uniformly $\frac12$)
-- statement:
--   **Theorem 3 up to one project, exact factor for every group size: $\frac{g+1}{2g}$.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{p\in P_0\cap A_i}c(p)/|N_p|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome. Then for every nonempty group $N'$ of $g=|N'|$ voters and every project $q\notin P^*$ approved by all members of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)\;>\;\frac{g+1}{2g}\,\alpha_E\,\frac{g\,B}{n}\;=\;\alpha_E\,\frac{(g+1)\,B}{2n}.
--   $$
--
--   The factor $\frac{g+1}{2g}$ cannot be improved for any $g$: for every $\theta>\frac{g+1}{2g}$ there is an instance with a violating group of size $g$. In particular the rule satisfies $\frac12\alpha_E$-budget EJR+ up to one project, and $\frac12$ is the best uniform factor. This settles the one-project part of Theorem 3: the exact factor is $1$ for a single voter, $3/4$ for pairs, and decreases to $1/2$.
--
--   **Formalization Note** The factor appears as `((N'.card + 1) / (2 * N'.card))`, in the same form as the matching upper-bound theorem.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_exact_group_factor {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (q : P) (hq : q ∈ commonApproved I N' \ Pstar) :
    ∃ i ∈ N', αE * (((N'.card : ℝ) + 1) / (2 * (N'.card : ℝ))) * (N'.card : ℝ) *
      I.budget / (n : ℝ) < costSatisfaction I i Pstar + I.cost q := by sorry

end MixedPB
