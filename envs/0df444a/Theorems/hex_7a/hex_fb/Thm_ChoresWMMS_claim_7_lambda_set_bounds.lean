-- Prove2me | Theorems.hex_7a.hex_fb.Thm_ChoresWMMS_claim_7_lambda_set_bounds
-- name    : ChoresWMMS.claim_7_lambda_set_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:58:03.016264+00:00
-- url     : https://prove2.me/theorems/7afb6076-e576-56c7-999f-11e8f1f8ef55
-- title:
--   Claim 7: $X_i=|S^i_\lambda|w_i$, $|S^i_\lambda|<L_i\Rightarrow X_i<\sum_{j<i}W_j$, $|S^i_\lambda|\le n_i\Rightarrow X_i\le W_i$
-- statement:
--   This formalizes the bounds on the $\lambda$-labelled sets in the proof of Claim 7 (Section 4.2, p. 14): "By Claim 1, the set $S^2_\lambda$ is a proper subset of $[1,L_2]$, so $|S^2_\lambda|<L_2$ and thus $X_2=|S^2_\lambda|\cdot w_2<W_1$. Since $|S^2_\lambda|$ is also no larger than the number of agents in $G_2$ … it also follows that $X_2\le W_2$." The same two bounds are then used "similarly, for any $i\ge2$".
--
--   Let the groups be $G_1,\dots,G_k$ with positive group weights $w_q$, sizes $n_q$, totals $W_q=n_qw_q$, and thresholds $L_i=(W_1+\dots+W_{i-1})/w_i$. Fix $1\le i\le k$. Let $S$ be a finite set of items, each assigned cost $c(e)=w_i$, and let $X_i=\sum_{e\in S}c(e)$. Then:
--
--   1. $X_i=|S|\cdot w_i$;
--   2. if $|S|<L_i$, then
--   $$
--   X_i<W_1+\dots+W_{i-1};
--   $$
--   3. if $|S|\le n_i$, then $X_i\le W_i$.
--
--   In the proof of Claim 7 these are the inputs $X_i\le W_1+\dots+W_{i-1}$ and $X_i\le W_i$ of the telescoping accounting `ChoresWMMS.claim_7_lambda_accounting`.
--
--   **Formalization Note** The cost function $c$ is arbitrary on items outside $S$. $L_i$ is the real number `threshold I i`, and $|S|$ is compared with it after casting to $\mathbb R$. Only positivity of the weights (`I.Valid`) is assumed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 7, p. 14: 'By Claim 1, the set S^2_lambda is a proper subset of [1, L_2], so |S^2_lambda| < L_2 and thus X_2 = |S^2_lambda| w_2 < W_1. Since |S^2_lambda| is also no larger than the number of agents in G_2 based on the structure of v*_{r1}, it also follows that X_2 <= W_2. Similarly, for any i >= 2, we have |S^{i+1}_lambda| < L_{i+1} by Claim 1 ...'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_7_lambda_set_bounds {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid)
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ numGroups I) (S : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ e ∈ S, c e = groupWeight I i) :
    ∑ e ∈ S, c e = S.card * groupWeight I i ∧
    ((S.card : ℝ) < threshold I i → ∑ e ∈ S, c e < ∑ j ∈ Ico 1 i, groupTotal I j) ∧
    (S.card ≤ groupSize I i → ∑ e ∈ S, c e ≤ groupTotal I i) := by sorry

end ChoresWMMS
