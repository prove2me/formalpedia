-- Prove2me | Theorems.hex_c5.hex_d3.Thm_MixedPB_theorem_3_equal_split_ejr_plus_two_projects_one_minus_half_log_two
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_two_projects_one_minus_half_log_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:21:37.654741+00:00
-- url     : https://prove2.me/theorems/c5d3358f-99a2-564a-ad76-407c8b6e7ac4
-- title:
--   Theorem 3 up to two projects holds with factor $1-\frac{\ln 2}{2}\approx 0.653$
-- statement:
--   **Theorem 3 up to two projects holds with the factor $1-\frac{\ln 2}{2}\approx0.653$.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then the outcome $P^*$ satisfies $\bigl(1-\frac{\ln2}{2}\bigr)\alpha_E$-budget EJR+ up to two projects (Definition 8 with $k=2$). That is, for every nonempty group $N'$ and every two projects $q_1,q_2\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q_1)+c(q_2)\;>\;\Bigl(1-\frac{\ln2}{2}\Bigr)\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   Theorem 3 of the source claims the factor $1$, which is false: the guarantee fails already at the factor $703/800$. The factor here improves the earlier $1-1/e\approx0.632$.
--
--   **Formalization Note** Stated with the platform definition `EJRPlusK` at factor `αE * (1 - Real.log 2 / 2)` and `k = 2`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_two_projects_one_minus_half_log_two {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (1 - Real.log 2 / 2)) 2 Pstar := by sorry

end MixedPB
