-- Prove2me | Theorems.hex_71.hex_20.Thm_ChoresWMMS_two_equal_agents_wmms_exists
-- name    : ChoresWMMS.two_equal_agents_wmms_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:35:35.259307+00:00
-- url     : https://prove2.me/theorems/71203651-2ed9-57de-a2f9-abb2aabd726f
-- title:
--   Two agents with $w_1=w_2$: an exact WMMS allocation exists (cut and choose)
-- statement:
--   With two agents of equal weight, a WMMS allocation of chores always exists.
--
--   Let $I$ be a valid instance with two agents $a_1,a_2$ of equal weight $w_1=w_2$ (and nonnegative additive costs). Then there is an allocation $(A_1,A_2)$ with
--   $$
--   v_1(A_1)\le\mathrm{WMMS}_1\qquad\text{and}\qquad v_2(A_2)\le\mathrm{WMMS}_2 ,
--   $$
--   i.e. a $1$-WMMS allocation.
--
--   The paper's abstract and introduction (p. 1) contrast this with the asymmetric case: "a WMMS allocation may not exist for any two agents with different weights, in sharp contrast to the symmetric case where an MMS allocation always exists" (Corollary 1). This lemma is that symmetric fact. With equal weights, WMMS coincides with MMS, and cut-and-choose produces an exact allocation.
-- source:
--   arXiv:2510.06581v2, abstract and Section 1 (p. 1): 'in sharp contrast to the symmetric case where an MMS allocation always exists'; contrast with Corollary 1 (p. 19).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem two_equal_agents_wmms_exists {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M) (hI : I.Valid)
    (hw : I.w 0 = I.w 1) : ∃ A : M → Fin 2, IsApproxWMMS I 1 A := by sorry

end ChoresWMMS
