-- Prove2me | Theorems.hex_6c.hex_94.Thm_MixedPB_theorem_3_holds_for_groups_of_at_most_two
-- name    : MixedPB.theorem_3_holds_for_groups_of_at_most_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:44:57.012934+00:00
-- url     : https://prove2.me/theorems/6c944418-826b-5f29-b227-c8c62e9ca56d
-- title:
--   Theorem 3 holds for groups of at most two voters
-- statement:
--   **Theorem 3 is true for groups of at most two voters.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome. Then for every nonempty group $N'$ with $|N'|\le2$ and every set $Q$ of exactly two projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\alpha^{\mathrm{Equal\text{-}Split}}\,\frac{|N'|\,B}{n}.
--   $$
--
--   In words: the guarantee claimed by Theorem 3 ($\alpha^{\mathrm{Equal\text{-}Split}}$-budget EJR+ up to any two projects) holds for all groups of size one or two. By [the counterexample with a group of four voters](p2m:theorem/b94f247a-6266-5079-ad54-83acb3276bce), it fails in general.
--
--   The reason is that Equal-Split overcharges a member of $N'$ (relative to $1/|N'|$ per unit of cost) only for projects with fewer than $|N'|\le |N_p|$ supporters. With $|N'|\le2$, these are single-supporter projects added by Greedy after rejecting $p$, and their total cost is below $c(p)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_holds_for_groups_of_at_most_two {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ 2)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = 2) :
    ∃ i ∈ N', αE * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by sorry

end MixedPB
