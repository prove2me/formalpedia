-- Prove2me | Theorems.hex_aa.hex_24.Thm_MixedPB_theorem_3_equal_split_ejr1_factor_upper_bound
-- name    : MixedPB.theorem_3_equal_split_ejr1_factor_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:53:16.815239+00:00
-- url     : https://prove2.me/theorems/aa248faa-ebce-52f9-b865-47710d478840
-- title:
--   Greedy + MES with Equal-Split: EJR1 fails at factor 445/514 of the minimum share
-- statement:
--   **For Greedy followed by MES with Equal-Split, $\theta\alpha_E$-budget EJR up to one project fails for every $\theta\ge 445/514\approx0.866$.**
--
--   Consider the following rule:
--
--   1. standard Greedy with budget $B_G$, started from $\emptyset$, produces $P_0$;
--   2. Equal-Split payments $\pi$ for $P_0$;
--   3. a pre-allocation profile $b$ with available share $\alpha$ (Definition 7);
--   4. the resulting minimum voter budget share $\alpha_E$ (Definition 9);
--   5. MES with cost satisfaction, started from $P_0$ with budgets $b$, produces $P^*$.
--
--   For every $\theta\ge 445/514$ there is an instance for which $P^*$ violates $\theta\alpha_E$-budget EJR up to one project (Definition 14). That is, some nonempty group $N'$ and some set $T$ of projects approved by all of $N'$ satisfy
--   $$
--   c(T)\le\theta\,\alpha_E\,\frac{|N'|\,B}{n},
--   $$
--   $T\not\subseteq P^*$, and every $i\in N'$ and every $p\in A_i\setminus P^*$ satisfy $c(T)\ge c(A_i\cap P^*)+c(p)$.
--
--   This is the $\alpha_E$-scale reading of Proposition 8. On that instance the minimum voter budget share is $\alpha_E=257/445$, and the violated group has $c(T)=\tfrac12|N'|B/n$, so the violation persists for every factor at least $\tfrac12/\alpha_E=445/514$. Together with the $\tfrac12\alpha_E$ guarantee for this rule, the best EJR1 factor lies in $[\tfrac12,\,445/514]$.
--
--   **Formalization Note** The statement is the negation of the universally quantified guarantee, over finite project types in `Type`.
--
--
--   **Update.** The upper side is now $\tfrac23$: [for every $\theta>\tfrac23$, $\theta\alpha_E$-EJR up to one project fails](p2m:theorem/2b3245b9-91e5-5bcb-97ae-f16d93e079c0). So the best factor lies in $[\tfrac12,\tfrac23]$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 8 (pp. 30-31) read at the alpha_E scale (Definition 9), Definition 14 (EJR up to one project).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_equal_split_ejr1_factor_upper_bound (θ : ℝ) (hθ : 445 / 514 ≤ θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (αE * θ) Pstar := by sorry

end MixedPB
