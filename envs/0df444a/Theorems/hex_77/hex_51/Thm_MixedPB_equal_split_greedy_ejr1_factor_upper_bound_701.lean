-- Prove2me | Theorems.hex_77.hex_51.Thm_MixedPB_equal_split_greedy_ejr1_factor_upper_bound_701
-- name    : MixedPB.equal_split_greedy_ejr1_factor_upper_bound_701
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:57:35.918156+00:00
-- url     : https://prove2.me/theorems/77517494-3698-5d64-8b4a-f4e32924cf79
-- title:
--   Equal-Split after Greedy: EJR1 factor at most $0.701$
-- statement:
--   **Equal-Split MES after Greedy is not $\theta\alpha^{\text{Equal-Split}}$-budget EJR1 for any $\theta\ge\frac{701}{1000}$.**
--
--   Let $\theta\ge\frac{701}{1000}$. It is **not** true that, for every instance, every standard Greedy outcome $P_0$ (budget $B_{\mathrm G}$, started from $\emptyset$) leads to an outcome satisfying $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to one project (Definition 14). Here the MES outcome $P^*$ is computed with cost satisfaction, started from $P_0$, using the Equal-Split pre-allocation $\pi$ (Method 3) and a pre-allocation profile $b$ (Definition 7), and $\alpha^{\text{Equal-Split}}$ is the resulting minimum voter budget share (Definition 9).
--
--   This improves the factor $\frac{445}{514}\approx0.866$ to $0.701$. Theorem 3 of the source claims factor $1$ (via EJR+ up to two projects).
--
--   **Note.** This bound is weaker than `MixedPB.theorem_3_equal_split_ejr1_fails_above_two_thirds` (factor $\tfrac23$), which was already on the platform, and than `MixedPB.equal_split_greedy_ejr1_factor_upper_bound_two_minus_sqrt2` (factor $2-\sqrt2\approx0.586$). The best known bracket for the EJR1 factor of Equal-Split after Greedy is $\bigl[\tfrac12,2-\sqrt2\bigr]$.
--
--   **Formalization Note** The instance has $17$ voters: $J=\{0,1,2\}$, outsiders $O=\{3,\dots,9\}$ and members $M=\{10,\dots,16\}$. There are $6$ projects:
--
--   - $F$, of cost $701$, approved by $J\cup O$;
--   - $q$, of cost $690$, approved by $J$;
--   - $E$, of cost $1400$, approved by $M$;
--   - three projects of cost $701$, approved by $J\cup M$.
--
--   Greedy with $B_{\mathrm G}=1391$ selects $F$ and then $q$. Water-filling at level $300$ leaves $J$ with no MES budget. MES buys $E$ at rate $1/7$, tied with the small projects, after which the members' remaining $700<701$ cannot fund a small project. The group $J\cup M$ of $10$ voters is cohesive for the three small projects ($c(T)=2103\le3000\theta$), while every member has $c(A_i\cap P^*)+701\le2101$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 3 (thm:equal_split_EJR), Definitions 7, 9, 14; Method 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_ejr1_factor_upper_bound_701 (θ : ℝ) (hθ : 701 / 1000 ≤ θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (αE * θ) Pstar := by sorry

end MixedPB
