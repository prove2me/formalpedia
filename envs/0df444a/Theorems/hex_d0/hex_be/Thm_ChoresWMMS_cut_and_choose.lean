-- Prove2me | Theorems.hex_d0.hex_be.Thm_ChoresWMMS_cut_and_choose
-- name    : ChoresWMMS.cut_and_choose
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:15:54.266621+00:00
-- url     : https://prove2.me/theorems/d0bea4bf-8d06-559c-855f-1aa47e24e379
-- title:
--   Cut and choose: two agents with equal weights admit a WMMS-fair allocation
-- statement:
--   This is the classical fact recalled at the start of Section 6 (p. 18): "for the case of two agents with equal weights, an exact MMS allocation always exists, which can be found by, for example, the cut-and-choose algorithm."
--
--   Let $I$ be an instance with two agents $a_1,a_2$ of equal positive weight $w_1=w_2$ and nonnegative costs for an arbitrary finite set $M$ of chores. Then there is an allocation $(A_1,A_2)$ that is WMMS-fair:
--   $$v_i(A_i)\le\mathrm{WMMS}_i\qquad(i=1,2).$$
--
--   With equal weights, $\mathrm{WMMS}_i$ is the maximin share $\mathrm{MMS}_i=\min_{(B_1,B_2)}\max_j v_i(B_j)$, so this is the existence of an exact MMS allocation of chores for two agents. It is the case $\alpha=1$ of Theorem 6, where $f(1)=1$.
--
--   **Formalization Note** Agents are `Fin 2`, so $a_1,a_2$ are agents `0,1`. WMMS-fair is `IsApproxWMMS I 1`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, p. 18: 'It is well-known that, for the case of two agents with equal weights, an exact MMS allocation always exists, which can be found by, for example, the cut-and-choose algorithm.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem cut_and_choose {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M)
    (hV : I.Valid) (hw : I.w 0 = I.w 1) :
    ∃ A : M → Fin 2, IsApproxWMMS I 1 A := by sorry

end ChoresWMMS
