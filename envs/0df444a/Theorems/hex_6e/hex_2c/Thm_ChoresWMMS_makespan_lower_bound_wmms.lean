-- Prove2me | Theorems.hex_6e.hex_2c.Thm_ChoresWMMS_makespan_lower_bound_wmms
-- name    : ChoresWMMS.makespan_lower_bound_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:08:45.698853+00:00
-- url     : https://prove2.me/theorems/6e2ca448-ebf5-5652-9c8c-0204b1a8e1e8
-- title:
--   Every allocation has $v_i(A_j)\ge\tau w_j$ $\Rightarrow$ $\mu_i\ge\tau w_i$ (Lemma 5.6)
-- statement:
--   A makespan lower bound gives a WMMS lower bound (Lemma 5.6).
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and nonnegative costs, let $i$ be an agent and $\tau\in\mathbb R$. Suppose that no allocation packs agent $i$'s costs into bins of capacities $\tau w_j$ with every bin strictly below capacity; that is, for every allocation $A$ some bin $j$ has
--   $$
--   v_i(A_j)\ge\tau\,w_j .
--   $$
--   Then
--   $$
--   \mu_i=\mathrm{WMMS}_i\ge\tau\,w_i .
--   $$
--
--   In Lemma 5.6 the WMMS is written as $\mu_i=w_i\tau^\star$, where $\tau^\star$ is the optimal makespan for row $i$ on machines of speeds $w_j$. A counting argument shows that a makespan $\tau<1/(\chi W_i)$ (respectively $\tau<1/\chi$ for the root) cannot accommodate all chores. This lemma converts that statement into the bounds $\mu_i\ge1/(\chi n_i)$ and $\mu_1\ge t/\chi$. It complements [scaled_packing_wmms_bound](p2m:theorem/5d39715e-ec16-54fd-9709-ac83e09943db), which gives upper bounds from packings.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 5.6, p. 14: 'For root group, suppose its makespan τ < 1/χ ... a contradiction. Hence µ1 = tτ ≥ t/χ. ... Thus τ ≥ 1/(χW_i), and µ_i = w_iτ ≥ 1/(χn_i).' WMMS as in Definition 3.1, eq. (1), p. 3.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem makespan_lower_bound_wmms {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (τ : ℝ)
    (hall : ∀ A : M → N, ∃ j, τ * I.w j ≤ I.cost i (bundle A j)) :
    τ * I.w i ≤ WMMS I i := by sorry

end ChoresWMMS
