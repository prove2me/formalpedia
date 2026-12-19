-- Prove2me | Theorems.hex_7b.hex_20.Thm_ChoresWMMS_wmms_item_monotone
-- name    : ChoresWMMS.wmms_item_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:47:32.775942+00:00
-- url     : https://prove2.me/theorems/7b20c1ff-440f-5f35-ad98-30063f1a5cb4
-- title:
--   Adding items or raising costs never lowers $\mathrm{WMMS}_i$
-- statement:
--   In the reduction to canonical instances (Appendix A.1, pp. 26–28), the step $I_1\to I_2$ adds, for every agent $a_i$, compensating items $e^i_j$ of nonnegative cost. The paper then asserts $\mathrm{WMMS}_i(I_2)=\mathrm{WMMS}_i(I_1)$. This lemma proves the easy half, $\mathrm{WMMS}_i(I_1)\le\mathrm{WMMS}_i(I_2)$, in general form: enlarging the item set or raising costs never lowers a WMMS value. (The reverse inequality is what the careful choice of compensating costs provides.)
--
--   Let $I=(N,M,w,v)$ and $I'=(N,M',w,v')$ have the same positive weights, and let $f:M\hookrightarrow M'$ be an injection. Fix an agent $a_i$ and assume
--
--   1. $v_i(e)\le v'_i(f(e))$ for every $e\in M$, and
--   2. $v'_i(e')\ge0$ for every $e'\in M'$.
--
--   Then
--   $$
--   \mathrm{WMMS}_i(I)\le\mathrm{WMMS}_i(I').
--   $$
--
--   For chores, a larger or costlier set of tasks can only raise an agent's maximin share.
--
--   **Formalization Note** Only agent $a_i$'s costs are constrained. The other agents' costs play no role in $\mathrm{WMMS}_i$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I1 -> I2 (compensating items M2_i with v'_i(e^i_j) = WMMS_i(I1) w_j / w_i - v_i(B^i_j) >= 0; 'WMMS_i(I2) = WMMS_i(I1)'), pp. 26-27.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_item_monotone {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : Instance N M)
    (I' : Instance N M') (f : M → M') (hf : Function.Injective f)
    (hw : I'.w = I.w) (hpos : ∀ j, 0 < I.w j) (i : N) (hv : ∀ e, I.v i e ≤ I'.v i (f e))
    (hnn : ∀ e', 0 ≤ I'.v i e') :
    WMMS I i ≤ WMMS I' i := by sorry

end ChoresWMMS
