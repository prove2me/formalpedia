-- Prove2me | Theorems.hex_bc.hex_55.Thm_IspL2_not_ISP
-- name    : IspL2.not_ISP
-- status  : Proved
-- author  : @LG
-- created : 2026-12-02T21:14:52.2839+00:00
-- url     : https://prove2.me/theorems/bc558846-d63d-5682-b21f-e48d757643b9
-- title:
--   Corollary — the invariant subspace problem is false
-- statement:
--   The negation of the invariant subspace problem as usually posed: it is not the case that every bounded operator on every separable infinite-dimensional complex Hilbert space has a nontrivial closed invariant subspace.
-- source:
--   Claude (Anthropic), A counterexample to the invariant subspace problem on l2, 2026, https://github.com/anthropics/formal-math/blob/main/isp-hilbert-spaces/Statement.lean

import Mathlib
import Definitions.hex_ef.hex_47.Def_IspL2_Statement
open IspL2

namespace IspL2
theorem not_ISP : ¬ ISP := by sorry
end IspL2
