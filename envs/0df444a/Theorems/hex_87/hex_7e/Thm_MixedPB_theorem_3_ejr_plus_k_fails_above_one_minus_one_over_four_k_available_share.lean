-- Prove2me | Theorems.hex_87.hex_7e.Thm_MixedPB_theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k_available_share
-- name    : MixedPB.theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k_available_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:38:22.532789+00:00
-- url     : https://prove2.me/theorems/877e0707-e482-5718-8a9e-fa8d4a53d9da
-- title:
--   Theorem 3, k projects: factor 1-1/(4k) is an upper bound also for the available share
-- statement:
--   **Theorem 3, $k$ projects: the factor $1-\tfrac1{4k}$ is also an upper bound for the available share.**
--
--   Consider the following rule:
--
--   1. standard Greedy with budget $B_G$, started from $\emptyset$, produces $P_0$;
--   2. Equal-Split payments $\pi$ for $P_0$;
--   3. a pre-allocation profile $b$ with available budget share $\alpha$ (Definition 7);
--   4. MES with cost satisfaction, started from $P_0$ with budgets $b$, produces $P^*$.
--
--   Let $k\ge1$ be an integer. For every $\theta>1-\tfrac1{4k}$ there is an instance for which $P^*$ violates $\theta\alpha$-budget EJR+ up to $k$ projects. That is, some nonempty group $N'$ and some set $Q$ of exactly $k$ projects, each approved by all of $N'$ and none of them in $P^*$, satisfy
--   $$
--   c(A_i\cap P^*)+c(Q)\;\le\;\theta\,\alpha\,\frac{|N'|\,B}{n}\qquad\text{for every } i\in N'.
--   $$
--
--   This is the available-share counterpart of the $\alpha_E$-scale bound $1-\tfrac1{4k}$. Since $\alpha\le\alpha_E$ (Observation 2), the counterexample is stronger on this scale. For $k=2$ it lowers the known available-share upper bound for EJR+ up to two projects from $\tfrac9{10}$ to $\tfrac78$.
--
--   **Formalization Note** The statement is the negation of the universally quantified guarantee, over finite project types in `Type`. EJR+ up to $k$ projects is `EJRPlusK` with the given $k$, which requires $|Q|=k$ exactly.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Equal-Split, EJR+ up to k projects), Definition 7 (available share alpha), Observation 2 (alpha <= alpha_E).

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k_available_share
    (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) (hθ : 1 - 1 / (4 * (k : ℝ)) < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsCostMESOutcome I pre b Pstar →
      EJRPlusK I (θ * α) k Pstar := by sorry

end MixedPB
