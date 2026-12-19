-- Prove2me | Theorems.hex_b9.hex_13.Thm_ChoresWMMS_identical_costs_wmms_fair
-- name    : ChoresWMMS.identical_costs_wmms_fair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:59:03.94606+00:00
-- url     : https://prove2.me/theorems/b913a50f-2d80-583f-abc4-0132eeb6e5cc
-- title:
--   Identical costs: every WMMS-defining partition is a WMMS-fair allocation
-- statement:
--   The lower-bound instances of Theorem 4 (Section 5.1, p. 16) and Theorem 5 assign the same cost function to all agents of a group, but different cost functions to different groups. This lemma shows that the heterogeneity across groups is essential: if all agents share one cost function, an exact WMMS allocation always exists, whatever the weights.
--
--   Let $I=(N,M,w,v)$ have positive weights, and suppose all agents have identical costs: $v_i(e)=v_j(e)$ for all agents $a_i,a_j$ and items $e$. Then:
--
--   1. for every agent $a_i$, every WMMS-defining partition $B$ of $a_i$ (that is, $v_i(B_j)/w_j\le\mathrm{WMMS}_i/w_i$ for all $j$) is a WMMS-fair allocation: $v_j(B_j)\le\mathrm{WMMS}_j$ for every agent $a_j$;
--   2. in particular, a WMMS-fair ($1$-WMMS) allocation exists.
--
--   So the impossibility results of Theorems 4–6 (no allocation is better than $(2-\epsilon)$-, $\alpha_n$-, or $f(\alpha)$-WMMS) are driven by the agents disagreeing about the costs, not by the weights alone.
--
--   **Formalization Note** No sign condition on the costs is needed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1 (WMMS-defining partition), p. 5; Section 5.1, proof of Theorem 4 ('The agents in the same group have the same valuation function'), p. 16; Definition 1, p. 6.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem identical_costs_wmms_fair {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hpos : ∀ j, 0 < I.w j)
    (hid : ∀ i j e, I.v i e = I.v j e) :
    (∀ i (B : M → N), IsWMMSDefining I i B → IsApproxWMMS I 1 B) ∧
      ∃ A : M → N, IsApproxWMMS I 1 A := by sorry

end ChoresWMMS
