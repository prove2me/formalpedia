-- Prove2me | Theorems.hex_b6.hex_8e.Thm_MixedPB_equal_split_greedy_min_share_ejr_two_violation_root2
-- name    : MixedPB.equal_split_greedy_min_share_ejr_two_violation_root2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:42:21.795959+00:00
-- url     : https://prove2.me/theorems/b68e6324-f240-5167-8d15-d95281fde33f
-- title:
--   Equal-Split after Greedy: EJR up to two projects fails above $\frac32(2-\sqrt{2})$
-- statement:
--   **Equal-Split MES after Greedy can violate $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to two projects for every $\theta>\frac32(2-\sqrt2)\approx0.8787$.**
--
--   Let $\theta>\frac32(2-\sqrt2)$. There is an instance with the following properties. Standard Greedy, started from $\emptyset$ with a positive budget $B_G$, produces $P_0$. MES with cost satisfaction, started from $P_0$ with the Equal-Split pre-allocation $\pi$ (Method 3) and a pre-allocation profile $b$ (Definition 7), produces $P^*$. Let $\alpha^{\text{Equal-Split}}$ be the minimum voter budget share (Definition 9). Then $P^*$ violates $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to $2$ projects (Definition 15). That is, some nonempty voter group $N'$ and some set $T$ of projects approved by all of $N'$ satisfy
--   $$
--   c(T)\le\theta\,\alpha^{\text{Equal-Split}}\,\frac{|N'|\,B}{n},\qquad |T\cap P^*|\le|T|-2,
--   $$
--   and $c(T)\ge c(A_i\cap P^*)+c(Q)$ for every $i\in N'$ and every set $Q\subseteq A_i\setminus P^*$ of at most two projects.
--
--   This improves the factor $\frac{10}{11}$ that `MixedPB.equal_split_greedy_min_share_ejr_k_violation_linear` gives for $k=2$. With the factor-$\tfrac12$ guarantee `MixedPB.equal_split_greedy_half_ejr_k`, the optimal factor for EJR up to two projects lies in $\bigl[\tfrac12,\frac32(2-\sqrt2)\bigr]$.
--
--   **Formalization Note** The witnesses form a family with $a$ voters $J$, $m$ outsiders $O$ and $m$ members $M$; put $g=a+m$, $u=\theta g/3$, $\lambda=\frac{g-u}{g-1}$ and $e=u-\lambda$. The projects are:
--
--   - $F$, of cost $e$, approved by $J\cup O$;
--   - one project $q_j$ for each $j\in J$, of cost $\lambda$, approved by $j$ alone;
--   - $E$, of cost $u$, approved by $M$;
--   - three projects of cost $u$, approved by $J\cup M$, which form $T$.
--
--   Greedy with budget $e+a\lambda$ selects $F$ and then every $q_j$. Every endowment equals $1$, and MES buys $E$ at rate $\frac1m$, tied with the projects of $T$. The construction works whenever
--   $$
--   3m<2\theta(a+m),\qquad 3a<\theta(2a+m-1),\qquad a\le m,\qquad 2\le m,\qquad \theta\le1 .
--   $$
--   Such integers exist for every $\theta>\frac32(2-\sqrt2)$, taking $m/a$ rational close to $\sqrt2$ and scaling. Larger $\theta$ follow by antitonicity in the share.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 3 (thm:equal_split_EJR), Theorem 4 (thm:violations), Definitions 7, 9, 15; Method 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_min_share_ejr_two_violation_root2 (θ : ℝ)
    (hθ : 3 * (2 - Real.sqrt 2) / 2 < θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G α αE : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ IsGreedyOutcome I .standard B_G ∅ P₀ ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsMinimumVoterBudgetShare I π b αE ∧
      IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I (θ * αE) 2 Pstar := by sorry

end MixedPB
