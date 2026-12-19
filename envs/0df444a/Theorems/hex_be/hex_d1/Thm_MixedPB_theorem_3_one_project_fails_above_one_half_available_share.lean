-- Prove2me | Theorems.hex_be.hex_d1.Thm_MixedPB_theorem_3_one_project_fails_above_one_half_available_share
-- name    : MixedPB.theorem_3_one_project_fails_above_one_half_available_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:31:15.03841+00:00
-- url     : https://prove2.me/theorems/bed1f3a7-accb-51ad-b9a5-583ac10a55a4
-- title:
--   Theorem 3, one project: factor 1/2 is exact also for the available share
-- statement:
--   **Theorem 3 with one project is exactly $\tfrac12$ also relative to the available share.**
--
--   Consider the following rule:
--
--   1. standard Greedy with budget $B_G$, started from $\emptyset$, produces $P_0$;
--   2. Equal-Split payments $\pi$ for $P_0$;
--   3. a pre-allocation profile $b$ with available budget share $\alpha$ (Definition 7);
--   4. MES with cost satisfaction, started from $P_0$ with budgets $b$, produces $P^*$.
--
--   For every $\theta>\tfrac12$ there is an instance for which $P^*$ violates $\theta\alpha$-budget EJR+ up to one project. That is, some nonempty group $N'$ and some project $q\notin P^*$ approved by all of $N'$ satisfy
--   $$
--   c(A_i\cap P^*)+c(q)\;\le\;\theta\,\alpha\,\frac{|N'|\,B}{n}\qquad\text{for every } i\in N'.
--   $$
--
--   Since $\alpha\le\alpha_E$ (Observation 2), Theorem 3's guarantee of $\tfrac12\alpha_E$-budget EJR+ up to one project implies $\tfrac12\alpha$-budget EJR+ up to one project. So the factor $\tfrac12$ is exact on the available-share scale as well as on the $\alpha_E$ scale.
--
--   **Formalization Note** The statement is the negation of the universally quantified guarantee, over finite project types in `Type`. EJR+ up to one project is `EJRPlusK` with $k=1$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Equal-Split), Definition 7 (available share alpha), Observation 2 (alpha <= alpha_E).

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_one_project_fails_above_one_half_available_share (θ : ℝ) (hθ : 1 / 2 < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsCostMESOutcome I pre b Pstar →
      EJRPlusK I (θ * α) 1 Pstar := by sorry

end MixedPB
