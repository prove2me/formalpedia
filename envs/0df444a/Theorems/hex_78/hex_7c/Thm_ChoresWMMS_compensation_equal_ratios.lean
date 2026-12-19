-- Prove2me | Theorems.hex_78.hex_7c.Thm_ChoresWMMS_compensation_equal_ratios
-- name    : ChoresWMMS.compensation_equal_ratios
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:27:39.32693+00:00
-- url     : https://prove2.me/theorems/787c4afe-cd30-520b-a701-66f4d107ffd8
-- title:
--   Step $I_1\to I_2$: $v'_i(B^i_j\cup\{e^i_j\})/w_j=\mathrm{WMMS}_i(I_1)/w_i$
-- statement:
--   This is the equal-ratio display of the step $I_1\to I_2$ in the proof of Theorem 1 (Appendix A.1, p. 27).
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and nonnegative costs. For each agent $a_l$, let $B^l=(B^l_1,\dots,B^l_n)$ be a WMMS-defining partition of $a_l$. The instance $I_2=(N,M\cup M^2,w,v')$ adds one item $e^l_j$ for every pair of agents $(a_l,a_j)$. Agent $a_l$'s cost for it is
--   $$v'_l(e^l_j)=\frac{\mathrm{WMMS}_l(I)}{w_l}\,w_j-v_l(B^l_j),$$
--   and every other agent's cost for it is $0$. Original items keep their costs.
--
--   Fix an agent $a_i$, and let $C$ be any partition of $M\cup M^2$ that puts every original item $e$ into the bundle $B^i_j$ containing it and puts $e^i_j$ into bundle $j$. The items of $M^2\setminus M^2_i$ may be distributed arbitrarily. Then:
--
--   1. every compensating item of $a_i$ has nonnegative cost, $v'_i(e^i_j)\ge0$;
--   2. for every agent $a_j$, $v'_i(C_j)=\dfrac{\mathrm{WMMS}_i(I)}{w_i}\,w_j$;
--   3. consequently,
--   $$
--   \frac{v'_i(B^i_1\cup\{e^i_1\})}{w_1}=\cdots=\frac{v'_i(B^i_n\cup\{e^i_n\})}{w_n}=\frac{\mathrm{WMMS}_i(I)}{w_i}.
--   $$
--
--   This is why the compensated bundles again form a WMMS partition of $a_i$ in $I_2$, so that $\mathrm{WMMS}_i(I_2)=\mathrm{WMMS}_i(I_1)$.
--
--   **Formalization Note** $I_2$ is `addWMMSCompensation I B`, with items `M ⊕ (N × N)`. The item $e^l_j$ is `Sum.inr (l, j)`. Here $I$ plays the role of the paper's $I_1$, and the partition $C$ is any map with `C (Sum.inl e) = B i e` and `C (Sum.inr (i, j)) = j`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I1 -> I2, p. 27: 'v'_i(B^i_1 ∪ {e^i_1})/w_1 = ... = v'_i(B^i_n ∪ {e^i_n})/w_n = WMMS_i(I1)/w_i', with items in M2 \ M2_i arbitrarily distributed.

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem compensation_equal_ratios {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (i : N) (C : M ⊕ (N × N) → N)
    (hC1 : ∀ e, C (Sum.inl e) = B i e) (hC2 : ∀ j, C (Sum.inr (i, j)) = j) :
    (∀ j, 0 ≤ (addWMMSCompensation I B).v i (Sum.inr (i, j))) ∧
    (∀ j, (addWMMSCompensation I B).cost i (bundle C j) = WMMS I i / I.w i * I.w j) ∧
    (∀ j, (addWMMSCompensation I B).cost i (bundle C j) / I.w j = WMMS I i / I.w i) := by sorry

end ChoresWMMS
