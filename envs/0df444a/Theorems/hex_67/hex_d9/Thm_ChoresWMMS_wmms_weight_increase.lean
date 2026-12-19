-- Prove2me | Theorems.hex_67.hex_d9.Thm_ChoresWMMS_wmms_weight_increase
-- name    : ChoresWMMS.wmms_weight_increase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:07:39.698805+00:00
-- url     : https://prove2.me/theorems/67d93d78-3f38-597c-ac18-305ba34912c2
-- title:
--   Raising weights: $\mathrm{WMMS}_i(I')\le\frac{w'_i}{w_i}\mathrm{WMMS}_i(I)$ when $w\le w'$
-- statement:
--   This is the inequality chain in the proof of Claim 9 (Appendix A.1, p. 26), stated for an arbitrary increase of the weights:
--
--   $$
--   \mathrm{WMMS}_i(I_1)\le w'_i\cdot\max_{a_j\in N}\frac{v_i(B_j)}{w'_j}\le\max_{a_j\in N}\mathrm{WMMS}_i(I)\cdot\frac{w_j\,w'_i}{w_i\,w'_j}.
--   $$
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and nonnegative costs. Let $I'=(N,M,w',v)$ have the same costs and weakly larger weights, $w_j\le w'_j$ for every agent $j$. Then for every agent $a_i$:
--
--   1. the WMMS grows at most by the agent's own weight ratio,
--   $$
--   \mathrm{WMMS}_i(I')\le\frac{w'_i}{w_i}\,\mathrm{WMMS}_i(I);
--   $$
--   2. consequently, if $w'_i\le c\,w_i$, then $\mathrm{WMMS}_i(I')\le c\,\mathrm{WMMS}_i(I)$.
--
--   Claim 9 is the special case where every weight is rounded up to a power-of-$\frac12$ fraction of $w_1$, so that $w_j\le w'_j<2w_j$ and $c=2$. The general form applies to any weight-rounding scheme that only increases weights.
--
--   **Formalization Note** `WMMS I i` is $\mathrm{WMMS}_i(I)$ as defined on the platform (minimum over all complete allocations of the unfairness ratio, times $w_i$). The hypothesis `I'.v = I.v` expresses that the costs are unchanged.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, proof of Claim 9, p. 26: 'WMMS_i(I1) <= w'_i · max_j v_i(B_j)/w'_j <= max_j WMMS_i(I) · w_j · w'_i/(w_i · w'_j) <= 2 WMMS_i(I), as w'_i < 2w_i and w'_j >= w_j'.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_weight_increase {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : Instance N M) (hI : I.Valid) (hv : I'.v = I.v)
    (hw : ∀ j, I.w j ≤ I'.w j) (i : N) :
    WMMS I' i ≤ I'.w i / I.w i * WMMS I i ∧
    ∀ c : ℝ, I'.w i ≤ c * I.w i → WMMS I' i ≤ c * WMMS I i := by sorry

end ChoresWMMS
