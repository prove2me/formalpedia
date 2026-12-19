-- Prove2me | Theorems.hex_b7.hex_09.Thm_MixedPB_equal_split_greedy_min_share_ejr_k_violation_linear
-- name    : MixedPB.equal_split_greedy_min_share_ejr_k_violation_linear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:03:01.07405+00:00
-- url     : https://prove2.me/theorems/b7095d33-42c3-5f9c-9b41-3feef7510b61
-- title:
--   Equal-Split after Greedy violates $\theta\alpha_E$-budget EJR up to $k$ for $\theta \ge \frac{4k+2}{4k+3}$
-- statement:
--   **Equal-Split MES after standard Greedy can violate $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to $k$ projects, for $\theta\ge\frac{4k+2}{4k+3}$.**
--
--   Fix an integer $k\ge1$ and a real number $\theta$ with
--   $$
--   \theta\ \ge\ \frac{4k+2}{4k+3}=1-\frac{1}{4k+3}.
--   $$
--   There is a participatory budgeting instance $I$ with $n$ voters and budget $B$, a Greedy budget $B_{\mathrm G}>0$, and sets of projects $P_0$ and $P^*$, with the following properties.
--
--   1. $P_0$ is an outcome of standard Greedy with budget $B_{\mathrm G}$, started from the empty set.
--   2. $\pi$ is the Equal-Split pre-allocation of $P_0$ (Method 3).
--   3. $b$ is a pre-allocation profile for $(P_0,\alpha,\pi)$ (Definition 7) for some $\alpha$.
--   4. $\alpha^{\text{Equal-Split}}$ is the minimum voter budget share (Definition 9).
--   5. $P^*$ is an outcome of MES with cost satisfaction, started from $P_0$ with budgets $b$.
--   6. $P^*$ does **not** satisfy $\theta\alpha^{\text{Equal-Split}}$-budget EJR up to $k$ projects (Definition 15).
--
--   This improves `MixedPB.equal_split_greedy_min_share_ejr_k_violation`, whose threshold is $1-\frac1{(k+2)^2}$. The gap to $1$ shrinks only linearly in $k$ rather than quadratically. Combined with `MixedPB.equal_split_greedy_half_ejr_k`, the optimal factor for Equal-Split after Greedy lies in $\bigl[\tfrac12,\frac{4k+2}{4k+3}\bigr)$ for every $k$.
--
--   **Formalization Note** Let $u=4k+2$, $s=u^2$ and $L=2k(s-1)$. There are $4k+1$ voters: $j$, outsiders $o_1,\dots,o_{2k}$ and members $m_1,\dots,m_{2k}$. The projects are:
--
--   - $F$, of cost $(2k+1)((2k-1)s+1)$, approved by $j$ and the outsiders;
--   - $q$, of cost $s-(2k+1)$, approved by $j$;
--   - $E$, of cost $2kL$, approved by the members;
--   - $4k^2+k$ small projects of cost $s$, approved by $j$ and the members.
--
--   Greedy picks $F$ and then $q$, and every endowment equals $L$. MES buys $E$ at rate $\frac1{2k}$, tied with the small projects, which exhausts the members. The group $\{j\}\cup\text{members}$ is cohesive for the small projects exactly when $\theta\ge\frac{u}{u+1}$. Every voter in the group has $c(A_i\cap P^*)\le4k^2s$, while $c(T)=(4k^2+k)s$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 3 (thm:equal_split_EJR), Theorem 4 (thm:violations), Definitions 7, 9, 15; Method 3

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_min_share_ejr_k_violation_linear (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) ≤ θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G α αE : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ IsGreedyOutcome I .standard B_G ∅ P₀ ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsMinimumVoterBudgetShare I π b αE ∧
      IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I (θ * αE) k Pstar := by sorry

end MixedPB
