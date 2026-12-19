-- Prove2me | Theorems.hex_c1.hex_5b.Thm_MixedPB_theorem_3_standard_greedy_constant_factor
-- name    : MixedPB.theorem_3_standard_greedy_constant_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:37:25.551898+00:00
-- url     : https://prove2.me/theorems/c15b10af-9470-5f5f-8059-aecc26215383
-- title:
--   Theorem 3 up to a constant factor: $\alpha_E/6$-budget EJR+ and $\alpha_E/3$-budget EJR+ up to two projects
-- statement:
--   **Theorem 3 holds up to a constant factor.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome. Then:
--
--   1. $P^*$ satisfies $\tfrac{\alpha_E}{6}$-budget EJR+: for every nonempty group $N'$ and every project $p\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(p)>\frac{\alpha_E}{6}\cdot\frac{|N'|\,B}{n};
--   $$
--   2. $P^*$ satisfies $\tfrac{\alpha_E}{3}$-budget EJR+ up to two projects: for every nonempty group $N'$ and every set $Q$ of exactly two projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\frac{\alpha_E}{3}\cdot\frac{|N'|\,B}{n}.
--   $$
--
--   Theorem 3 of the source claims these properties with the factor $\alpha_E$ itself (for EJR+ up to two projects). That claim fails for groups of three or more voters, see [the counterexample for groups of three](p2m:theorem/07928ecc-3f1b-5b46-b52c-0026a94096c2), but by this theorem it is off by at most a constant factor, for groups of every size and with no restriction on how Greedy was run.
--
--   **Formalization Note** The guarantees are stated with the platform definitions `EJRPlus` and `EJRPlusK` (budget EJR+ up to $k$ projects with $k=2$), with the cost function as satisfaction function.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_standard_greedy_constant_factor {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlus I (αE / 6) Pstar ∧ EJRPlusK I (αE / 3) 2 Pstar := by sorry

end MixedPB
