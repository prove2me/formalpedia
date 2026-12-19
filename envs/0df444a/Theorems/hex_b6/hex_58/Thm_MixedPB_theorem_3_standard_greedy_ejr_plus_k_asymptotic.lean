-- Prove2me | Theorems.hex_b6.hex_58.Thm_MixedPB_theorem_3_standard_greedy_ejr_plus_k_asymptotic
-- name    : MixedPB.theorem_3_standard_greedy_ejr_plus_k_asymptotic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:44:06.195979+00:00
-- url     : https://prove2.me/theorems/b658d22f-a0eb-5b7d-a6a2-3aa968e6fefb
-- title:
--   Theorem 3 asymptotically: $\alpha_E\frac{k-2}{k-1}$-budget EJR+ up to $k$ projects
-- statement:
--   **Theorem 3 holds asymptotically for EJR+ up to $k$ projects.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome, and let $k\ge3$. Then $P^*$ satisfies $\alpha_E\frac{k-2}{k-1}$-budget EJR+ up to $k$ projects. That is, for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\alpha_E\,\frac{k-2}{k-1}\cdot\frac{|N'|\,B}{n}.
--   $$
--
--   Theorem 3 of the source claims $\alpha_E$-budget EJR+ up to two projects for this mixed rule. That claim fails (see [the counterexample for groups of three](p2m:theorem/07928ecc-3f1b-5b46-b52c-0026a94096c2) and [the failure at $703/800$](p2m:theorem/b94f247a-6266-5079-ad54-83acb3276bce)). This theorem shows that the claimed factor $\alpha_E$ is recovered in the limit $k\to\infty$ when the group may add $k$ projects instead of two. For a constant-factor guarantee with one or two projects, see [the companion result](p2m:theorem/c15b10af-9470-5f5f-8059-aecc26215383).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_standard_greedy_ejr_plus_k_asymptotic {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 3 ≤ k) :
    EJRPlusK I (αE * ((k : ℝ) - 2) / ((k : ℝ) - 1)) k Pstar := by sorry

end MixedPB
