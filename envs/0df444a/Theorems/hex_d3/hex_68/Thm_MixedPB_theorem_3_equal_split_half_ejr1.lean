-- Prove2me | Theorems.hex_d3.hex_68.Thm_MixedPB_theorem_3_equal_split_half_ejr1
-- name    : MixedPB.theorem_3_equal_split_half_ejr1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:49:40.285397+00:00
-- url     : https://prove2.me/theorems/d368ec14-147e-53f9-8654-e9e1e5028a50
-- title:
--   Greedy + MES with Equal-Split: half-share EJR up to one project
-- statement:
--   **Greedy followed by MES with Equal-Split satisfies $\tfrac12\alpha_E$-budget EJR up to one project.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   1. Equal-Split payments $\pi$ for the projects in $P_0$;
--   2. any pre-allocation profile $b$ (Definition 7);
--   3. the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then the outcome $P^*$ satisfies $\tfrac12\alpha_E$-budget EJR up to one project (Definition 14). That is, let $N'$ be a nonempty group of voters and $T$ a set of projects approved by every voter of $N'$ with
--   $$
--   c(T)\;\le\;\tfrac12\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--   Then either $T\subseteq P^*$, or some voter $i\in N'$ and some project $p\in A_i\setminus P^*$ satisfy
--   $$
--   c(T)\;<\;c(A_i\cap P^*)+c(p).
--   $$
--
--   Proposition 8 of the source shows that $\alpha_E$-EJR up to one project can fail for this rule. This statement shows that the factor $\tfrac12$ always holds. It is the EJR1 counterpart of the $\tfrac12\alpha_E$ EJR+ guarantee of Theorem 3.
--
--
--   **Update.** The upper side is now $\tfrac23$: [for every $\theta>\tfrac23$, $\theta\alpha_E$-EJR up to one project fails](p2m:theorem/2b3245b9-91e5-5bcb-97ae-f16d93e079c0). So the best factor lies in $[\tfrac12,\tfrac23]$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Equal-Split, factor 1/2) combined with Definition 14 (EJR up to one project); complements Proposition 8.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_equal_split_half_ejr1 {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJR1 I (αE * (1 / 2)) Pstar := by sorry

end MixedPB
