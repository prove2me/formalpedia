-- Prove2me | Theorems.hex_b1.hex_7b.Thm_ChoresWMMS_compensation_property_2
-- name    : ChoresWMMS.compensation_property_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:31:04.506019+00:00
-- url     : https://prove2.me/theorems/b17bba42-a21e-52f8-adf6-babc945f1dfe
-- title:
--   Theorem 1, step $I_1\to I_2$: WMMS is preserved and $\mathrm{WMMS}_i=w_i\,v'_i(M')/\sum_l w_l$
-- statement:
--   This is the step $I_1\to I_2$ in the proof of Theorem 1 (Appendix A.1): compensating items make each agent's weighted maximin share proportional to her total cost.
--
--   Let $I_1=(N,M,w,v)$ be an instance with positive weights and non-negative costs. For each agent $a_i$, fix a WMMS-defining partition $B^i=(B^i_1,\dots,B^i_n)$ of $M$. Form $I_2=(N,M\cup M^2,w,v')$ as follows.
--
--   1. $v'$ agrees with $v$ on $M$.
--   2. For each pair $(i,j)$ there is a new item $e^i_j$. Agent $a_i$'s cost for it is
--   $$v'_i(e^i_j)=\frac{\mathrm{WMMS}_i(I_1)}{w_i}\,w_j-v_i(B^i_j),$$
--   and every other agent's cost for it is $0$.
--
--   Then for every agent $a_i$:
--
--   1. $I_2$ is again a valid instance: all costs are non-negative;
--   2. the WMMS is unchanged:
--   $$\mathrm{WMMS}_i(I_2)=\mathrm{WMMS}_i(I_1);$$
--   3. property (2) holds:
--   $$\mathrm{WMMS}_i(I_2)=w_i\cdot\frac{v'_i(M\cup M^2)}{\sum_{l\in[n]}w_l}.$$
--
--   Property (2) is the second of the five properties that make up a canonical instance. Together with Claim 10, it shows that the transformation $I_1\to I_2$ loses nothing.
--
--   **Formalization Note.** $I_2$ is `addWMMSCompensation I B`, whose item type is `M ⊕ (N × N)`. The pair `(i, j)` is the item $e^i_j$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, p. 27, step I1 -> I2: v'_i(e^i_j) = WMMS_i(I1)/w_i * w_j - v_i(B^i_j); 'WMMS_i(I2) = WMMS_i(I1)' and 'WMMS_i(I2) = w_i * v'_i(M') / sum_j w_j' (property (2))

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem compensation_property_2 {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (i : N) :
    (addWMMSCompensation I B).Valid ∧
    WMMS (addWMMSCompensation I B) i = WMMS I i ∧
    WMMS (addWMMSCompensation I B) i =
      I.w i * (addWMMSCompensation I B).cost i univ / ∑ l, I.w l := by sorry

end ChoresWMMS
