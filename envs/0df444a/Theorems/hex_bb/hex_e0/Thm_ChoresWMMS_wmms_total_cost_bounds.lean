-- Prove2me | Theorems.hex_bb.hex_e0.Thm_ChoresWMMS_wmms_total_cost_bounds
-- name    : ChoresWMMS.wmms_total_cost_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:49:59.506668+00:00
-- url     : https://prove2.me/theorems/bbe0bb58-9e5e-5628-8664-8e1c979a36ab
-- title:
--   $\frac{w_i v_i(M)}{\sum_j w_j}\le\mathrm{WMMS}_i\le\frac{w_i v_i(M)}{w_j}$ for every agent $a_j$
-- statement:
--   Section 2.1 (p. 5) observes that $\mathrm{WMMS}_i\ge w_i\cdot v_i(M)$ (for normalized weights), so WMMS relaxes proportionality. Example 1 (p. 6) computes $\mathrm{WMMS}_1$ by comparing the allocation that gives every item to the heaviest agent $a_1$ with the others. This lemma gives both bounds for arbitrary positive (not necessarily normalized) weights.
--
--   Let $I=(N,M,w,v)$ have positive weights, and let agent $a_i$ have nonnegative costs. Then
--
--   1. for every agent $a_j$,
--   $$
--   \mathrm{WMMS}_i\le\frac{w_i\,v_i(M)}{w_j};
--   $$
--   2. (proportional lower bound)
--   $$
--   \frac{w_i\,v_i(M)}{\sum_{j\in N}w_j}\le\mathrm{WMMS}_i.
--   $$
--
--   Taking $a_j$ to be the heaviest agent in part 1 gives
--   $$
--   \frac{w_i\,v_i(M)}{\sum_jw_j}\le\mathrm{WMMS}_i\le\frac{w_i\,v_i(M)}{\max_jw_j}.
--   $$
--   So $\mathrm{WMMS}_i/(w_iv_i(M))$ always lies between $1/\sum_jw_j$ and $1/\max_jw_j$. The two ends differ by at most a factor $n$, and they coincide when one agent carries essentially all the weight, as in the right profile of Example 1, where $\mathrm{WMMS}_1=1$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1, p. 5 ('It is clear that WMMS_i >= w_i v_i(M)'); Example 1, p. 6 (WMMS_1 = (1-eps) min{v_1({e1,e2})/(1-eps), v_1(e1)/eps}).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_total_cost_bounds {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    (∀ j, WMMS I i ≤ I.w i * I.cost i univ / I.w j) ∧
      I.w i * I.cost i univ / ∑ j, I.w j ≤ WMMS I i := by sorry

end ChoresWMMS
