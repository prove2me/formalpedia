-- Prove2me | Theorems.hex_96.hex_d1.Thm_ChoresWMMS_item_cost_upper_bound
-- name    : ChoresWMMS.item_cost_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:37:13.290363+00:00
-- url     : https://prove2.me/theorems/96d1700d-dd44-54d0-abad-af10e567abbb
-- title:
--   Single-item bound $v_i(e)\le \frac{\mathrm{WMMS}_i}{w_i}\max_j w_j$
-- statement:
--   This lemma isolates a fact used implicitly in the step $I_3\to I_4$ of Appendix A.1 (p. 27) and in Definition 2 (p. 7). There, every cost $v_i(e)$ is rounded down to $w_1/2^{q}$ with $q=\lceil\log_{1/2}(v_i(e)/w_1)\rceil$, and the exponent must be a nonnegative integer. This needs $v_i(e)\le w_1$, which holds because $e$ lies in some bundle $B^i_j$ of a WMMS-defining partition and $v_i(e)\le v_i(B^i_j)=w_j\le w_1$.
--
--   Let $I=(N,M,w,v)$ have positive weights, and let agent $a_i$ have nonnegative costs. Then:
--
--   1. every item $e$ has an agent $a_j$ (the one receiving $e$ in an optimal partition for $a_i$) with
--   $$
--   v_i(e)\le\frac{\mathrm{WMMS}_i}{w_i}\,w_j;
--   $$
--   2. consequently, if $w_j\le W$ for all $j$ (e.g. $W=w_1=\max_jw_j$), then for every item $e$
--   $$
--   v_i(e)\le\frac{\mathrm{WMMS}_i}{w_i}\,W.
--   $$
--
--   In particular, when $\mathrm{WMMS}_i=w_i$ (the proportional property of canonical instances), every single item costs agent $a_i$ at most the largest weight $w_1$.
--
--   **Formalization Note** Only agent $a_i$'s costs need to be nonnegative.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I3 -> I4, p. 27 (q = ceil(log_{1/2}(v_i(e)/w_1)), v_i(B^i_j) = w_j); Definition 2 (Normalized Valuations, v_i(e) = w_1/2^p with p >= 0), p. 7.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem item_cost_upper_bound {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    (∀ e, ∃ j, I.v i e ≤ WMMS I i / I.w i * I.w j) ∧
      ∀ W : ℝ, (∀ j, I.w j ≤ W) → ∀ e, I.v i e ≤ WMMS I i / I.w i * W := by sorry

end ChoresWMMS
