-- Prove2me | Theorems.hex_5d.hex_18.Thm_MixedPB_theorem_3_holds_for_groups_of_at_most_k
-- name    : MixedPB.theorem_3_holds_for_groups_of_at_most_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:08:29.853145+00:00
-- url     : https://prove2.me/theorems/5d185cd3-05c0-5d96-8542-036231570b7a
-- title:
--   Theorem 3 for EJR+ up to $k$ projects holds for groups of at most $k$ voters
-- statement:
--   **Theorem 3 holds for groups of at most $k$ voters, for EJR+ up to $k$ projects.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome and $k\in\mathbb N$. Then for every nonempty group $N'$ with $|N'|\le k$ and every set $Q$ of exactly $k$ projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   For $k=2$ this is [the result for groups of at most two](p2m:theorem/6c944418-826b-5f29-b227-c8c62e9ca56d), and the bound on the group size is then sharp ([groups of three fail](p2m:theorem/07928ecc-3f1b-5b46-b52c-0026a94096c2)). For general $k$, [the counterexample family](p2m:theorem/b94cf6da-6373-53d9-b10f-1489701676c6) uses groups of $k+2$ voters.
--
--   The reason is that Equal-Split overcharges a member of a group of size $g\le|N_p|$, relative to $1/g$ per unit of cost, by at most $(g-1)$ times that member's payment for projects with fewer supporters than $p$. That payment is below $c(p)$ by the [low-support bound](p2m:theorem/fcee24e2-806a-5a02-b7aa-00fab3607869). Taking $p$ to be the cheapest project of $Q$, we get $(g-1)c(p)\le c(Q)-c(p)$ when $g\le k$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_holds_for_groups_of_at_most_k {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ k)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k) :
    ∃ i ∈ N', αE * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by sorry

end MixedPB
