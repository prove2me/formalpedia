-- Prove2me | Theorems.hex_6f.hex_f4.Thm_MixedPB_equal_split_greedy_ejr1_factor_upper_bound_sqrt13
-- name    : MixedPB.equal_split_greedy_ejr1_factor_upper_bound_sqrt13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:14:17.001623+00:00
-- url     : https://prove2.me/theorems/6ff4f53b-4ec2-568d-a400-f6aec88f7d09
-- title:
--   Equal-Split after Greedy: EJR1 factor at most $\frac{5-\sqrt{13}}{2}$
-- statement:
--   **Equal-Split MES after Greedy is not $\theta\alpha^{\text{Equal-Split}}$-budget EJR1 for any $\theta>\frac{5-\sqrt{13}}{2}\approx0.6972$.**
--
--   Let $\theta>\frac{5-\sqrt{13}}2$. It is **not** true that, for every instance, every standard Greedy outcome $P_0$ (started from $\emptyset$) leads to an outcome satisfying $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to one project (Definition 14). Here the MES outcome $P^*$ is computed with cost satisfaction from $P_0$, using the Equal-Split pre-allocation $\pi$ (Method 3) and a pre-allocation profile $b$ (Definition 7), and $\alpha^{\text{Equal-Split}}$ is the minimum voter budget share (Definition 9).
--
--   This sharpens the bound $\frac{701}{1000}$ of `MixedPB.equal_split_greedy_ejr1_factor_upper_bound_701`.
--
--   **Note.** This bound is weaker than `MixedPB.theorem_3_equal_split_ejr1_fails_above_two_thirds` (factor $\tfrac23$), which was already on the platform, and than `MixedPB.equal_split_greedy_ejr1_factor_upper_bound_two_minus_sqrt2` (factor $2-\sqrt2\approx0.586$). The best known bracket for the EJR1 factor of Equal-Split after Greedy is $\bigl[\tfrac12,2-\sqrt2\bigr]$.
--
--   **Formalization Note** The witnesses form a family with $a$ zero-budget voters $J$, $m$ outsiders and $m$ members. With $s=\theta(a+m)/3$, the projects are:
--
--   - $F$, of cost $s$, approved by $J$ and the outsiders;
--   - $q$, of cost $a(1-\theta/3)$, approved by $J$;
--   - $E$, of cost $\min(m,2s)$, approved by the members;
--   - three small projects of cost $s$, approved by $J$ and the members.
--
--   All endowments equal $1$. The construction works whenever
--   $$
--   \frac{m}{a+m}<\theta,\qquad \frac{3a}{2a+m}<\theta,\qquad \theta\le\frac45 .
--   $$
--   Such integers exist exactly when $\theta>\frac{5-\sqrt{13}}2$, by choosing $m/a$ rational close to $\frac{1+\sqrt{13}}2$. Larger $\theta$ follow by antitonicity of EJR1 in the share.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 3 (thm:equal_split_EJR), Definitions 7, 9, 14; Method 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_ejr1_factor_upper_bound_sqrt13 (θ : ℝ)
    (hθ : (5 - Real.sqrt 13) / 2 < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (αE * θ) Pstar := by sorry

end MixedPB
