-- Prove2me | Theorems.hex_a1.hex_4a.Thm_MixedPB_theorem_3_equal_split_ejr_plus_one_project_criterion
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_one_project_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:10:28.054154+00:00
-- url     : https://prove2.me/theorems/a14a1559-9cf4-5983-bbcc-02198483ab60
-- title:
--   Theorem 3 up to one project: factor $\gamma$ whenever $2\gamma\le 1+\gamma\ln\gamma$ (e.g. $0.317$)
-- statement:
--   **Theorem 3, one-project version: a sharp criterion for the factor.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome. Then:
--
--   1. for every $\gamma\in(0,1]$ with
--   $$
--   2\gamma\le 1+\gamma\ln\gamma,
--   $$
--   $P^*$ satisfies $\gamma\,\alpha_E$-budget EJR+ up to one project;
--   2. in particular, $P^*$ satisfies $\tfrac{317}{1000}\,\alpha_E$-budget EJR+ up to one project.
--
--   Here "$\gamma\alpha_E$-budget EJR+ up to one project" means: for every nonempty group $N'$ and every project $q\notin P^*$ approved by all voters of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)>\gamma\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   The admissible set in item 1 is an interval $(0,\gamma^*]$ with $\gamma^*\approx0.3178$ the root of $2\gamma=1+\gamma\ln\gamma$. This is the largest factor that the log-condition form of Theorem 3 yields for $k=1$, and it improves the factor $3/10$. The source's Theorem 3 concerns EJR+ up to two projects; failure of the two-project guarantee at the factor $703/800$ also bounds the one-project factor from above, since a violating pair of projects yields a violating single project.
--
--   **Formalization Note** The statement uses the platform definitions `IsGreedyOutcome`, `IsEqualSplitPayment`, `IsPreallocationProfile`, `IsMinimumVoterBudgetShare`, `IsCostMESOutcome` and `EJRPlusK` (here with $k=1$). The parameter $\alpha$ of the pre-allocation profile is arbitrary.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_one_project_criterion {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 → 2 * γ ≤ 1 + γ * Real.log γ → EJRPlusK I (αE * γ) 1 Pstar) ∧
    EJRPlusK I (αE * (317 / 1000)) 1 Pstar := by sorry

end MixedPB
