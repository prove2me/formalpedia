-- Prove2me | Theorems.hex_9b.hex_eb.Thm_MixedPB_theorem_3_equal_split_ejr1_fails_above_two_thirds_available_share
-- name    : MixedPB.theorem_3_equal_split_ejr1_fails_above_two_thirds_available_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:27:24.34007+00:00
-- url     : https://prove2.me/theorems/9bebe678-974d-5244-a389-9ada504331da
-- title:
--   Proposition 8 sharpened: EJR1 fails above two thirds of the available share
-- statement:
--   **Proposition 8 sharpened: after standard Greedy, MES with Equal-Split can violate $\theta\alpha$-budget EJR up to one project for every $\theta>\tfrac23$.**
--
--   Consider the following rule:
--
--   1. standard Greedy with budget $B_G$, started from $\emptyset$, produces $P_0$;
--   2. Equal-Split payments $\pi$ for $P_0$;
--   3. a pre-allocation profile $b$ with available budget share $\alpha$ (Definition 7);
--   4. MES with cost satisfaction, started from $P_0$ with budgets $b$, produces $P^*$.
--
--   For every $\theta>\tfrac23$ there is an instance for which $P^*$ violates $\theta\alpha$-budget EJR up to one project (Definition 14). That is, some nonempty group $N'$ and some set $T$ of projects approved by all of $N'$ satisfy
--   $$
--   c(T)\le\theta\,\alpha\,\frac{|N'|\,B}{n},
--   $$
--   $T\not\subseteq P^*$, and every $i\in N'$ and every $p\in A_i\setminus P^*$ satisfy $c(T)\ge c(A_i\cap P^*)+c(p)$.
--
--   Proposition 8 of the source shows this for $\theta=1$ (available share $\alpha=\tfrac12$). Since $\alpha\le\alpha_E$ (Observation 2), the statement also implies that $\theta\alpha_E$-budget EJR up to one project fails for every $\theta>\tfrac23$. In the other direction, $\tfrac12\alpha_E$-budget EJR up to one project always holds, and so does $\tfrac12\alpha$-budget EJR up to one project.
--
--   **Formalization Note** The statement is the negation of the universally quantified guarantee, over finite project types in `Type`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 8 (pp. 30-31: Equal-Split violates alpha-EJR up to one project after Greedy), Definition 14, Observation 2.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_equal_split_ejr1_fails_above_two_thirds_available_share (θ : ℝ)
    (hθ : 2 / 3 < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (θ * α) Pstar := by sorry

end MixedPB
