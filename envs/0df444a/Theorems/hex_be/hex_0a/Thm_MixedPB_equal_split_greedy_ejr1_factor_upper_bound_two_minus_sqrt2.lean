-- Prove2me | Theorems.hex_be.hex_0a.Thm_MixedPB_equal_split_greedy_ejr1_factor_upper_bound_two_minus_sqrt2
-- name    : MixedPB.equal_split_greedy_ejr1_factor_upper_bound_two_minus_sqrt2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:36:31.277408+00:00
-- url     : https://prove2.me/theorems/be0a6118-7caa-5fe2-89da-5ed7dbc60f91
-- title:
--   Equal-Split after Greedy: EJR1 factor at most $2-\sqrt{2}$
-- statement:
--   **Equal-Split MES after Greedy is not $\theta\alpha^{\text{Equal-Split}}$-budget EJR1 for any $\theta>2-\sqrt2\approx0.5858$.**
--
--   Let $\theta>2-\sqrt2$. It is **not** true that, for every instance, every standard Greedy outcome $P_0$ (started from $\emptyset$) leads to an outcome satisfying $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to one project (Definition 14). Here the MES outcome $P^*$ is computed with cost satisfaction from $P_0$, using the Equal-Split pre-allocation $\pi$ (Method 3) and a pre-allocation profile $b$ (Definition 7), and $\alpha^{\text{Equal-Split}}$ is the minimum voter budget share (Definition 9). A violation means that some nonempty voter group $N'$ and some set $T$ of projects approved by all of $N'$ satisfy
--   $$
--   c(T)\le\theta\,\alpha^{\text{Equal-Split}}\,\frac{|N'|\,B}{n},
--   $$
--   $T\not\subseteq P^*$, and $c(T)\ge c(A_i\cap P^*)+c(p)$ for every $i\in N'$ and every $p\in A_i\setminus P^*$.
--
--   This improves the bound $\tfrac23$ of `MixedPB.theorem_3_equal_split_ejr1_fails_above_two_thirds`. With the positive result at factor $\tfrac12$ (`MixedPB.theorem_3_equal_split_half_ejr1`), the optimal EJR1 factor of Equal-Split after Greedy lies in $\bigl[\tfrac12,\,2-\sqrt2\bigr]$.
--
--   **Formalization Note** The witnesses form a family with $a$ voters $J$, $m$ outsiders $O$ and $m$ members $M$; put $g=a+m$, $u=\theta g/2$, $\lambda=\frac{g-u}{g-1}$ and $e=u-\lambda$. The projects are:
--
--   - $F$, of cost $e$, approved by $J\cup O$;
--   - one project $q_j$ for each $j\in J$, of cost $\lambda$, approved by $j$ alone;
--   - $E$, of cost $u$, approved by $M$;
--   - $x$ and $y$, of cost $u$, approved by $J\cup M$.
--
--   Greedy with budget $e+a\lambda$ selects $F$ and then every $q_j$. Every endowment equals $1$, and the voters in $J$ get no MES budget, since $\pi_j=\frac eg+\lambda=1$. MES buys $E$ at rate $\frac1m$, tied with $x$ and $y$, and the group $J\cup M$ with $T=\{x,y\}$ is a violation. The construction works whenever
--   $$
--   m<\theta(a+m),\qquad 2a<\theta(2a+m-1),\qquad a\le m,\qquad 2\le m,\qquad \theta\le1 .
--   $$
--   Such integers exist for every $\theta>2-\sqrt2$, taking $m/a$ rational close to $\sqrt2$ and scaling $a$ and $m$ up. Larger $\theta$ follow by antitonicity of EJR1 in the share.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 3 (thm:equal_split_EJR), Definitions 7, 9, 14; Method 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_ejr1_factor_upper_bound_two_minus_sqrt2 (θ : ℝ)
    (hθ : 2 - Real.sqrt 2 < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (αE * θ) Pstar := by sorry

end MixedPB
