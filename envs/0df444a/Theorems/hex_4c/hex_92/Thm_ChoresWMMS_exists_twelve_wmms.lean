-- Prove2me | Theorems.hex_4c.hex_92.Thm_ChoresWMMS_exists_twelve_wmms
-- name    : ChoresWMMS.exists_twelve_wmms
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:15.124717+00:00
-- url     : https://prove2.me/theorems/4c922357-d033-51ee-91d7-63f183a68285
-- title:
--   Main result — a 12-WMMS allocation always exists
-- statement:
--   Every chore-allocation instance — a nonempty finite set of agents with positive weights, a finite set of indivisible items and nonnegative additive costs — has a 12-WMMS allocation: a complete allocation $A$ with $v_i(A_i)\le 12\,\mathrm{WMMS}_i$ for every agent $i$.
--
--   Differences from the source:
--   - generalization: weights normalized (∑ w_i = 1, 0 < w_i < 1) and sorted w_1 ≥ ⋯ ≥ w_n → any positive weights in any order (Instance.Valid); reason: WMMS is invariant under scaling all weights (p. 5) and every notion is invariant under relabelling agents; the paper's instances are the special case
--   - encoding: agents a_1..a_n and items e_1..e_m; an allocation is an n-partition of M → a nonempty finite agent type N and a finite item type M; an allocation is a map A : M → N with bundles A_j = A⁻¹(j); reason: the same complete partitions with empty bundles allowed; the paper's N is nonempty
-- source:
--   arXiv:2510.06581v2, Section 4.1, p. 9 (combining Theorems 1 and 3)

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

/-- Main result (arXiv:2510.06581v2, Section 4.1, p. 9): every chore-allocation instance (finitely
many agents with positive weights, finitely many items, nonnegative additive costs) has a
12-WMMS allocation. -/
theorem exists_twelve_wmms (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I 12 A := by sorry

end ChoresWMMS
