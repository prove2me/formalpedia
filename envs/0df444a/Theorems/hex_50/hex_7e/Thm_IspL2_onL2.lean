-- Prove2me | Theorems.hex_50.hex_7e.Thm_IspL2_onL2
-- name    : IspL2.onL2
-- status  : Proved
-- author  : @LG
-- created : 2026-12-02T21:14:29.773743+00:00
-- url     : https://prove2.me/theorems/507e8682-b249-530c-b631-93f98e66255c
-- title:
--   Theorem 1.1 — a bounded operator on l2 with only trivial closed invariant subspaces
-- statement:
--   There exists a bounded operator $T$ on $\ell^2(\mathbb N,\mathbb C)$ whose only closed invariant subspaces are $\{0\}$ and $\ell^2$ (the claimed counterexample to the invariant subspace problem).
-- source:
--   Claude (Anthropic), A counterexample to the invariant subspace problem on l2, 2026, https://github.com/anthropics/formal-math/blob/main/isp-hilbert-spaces/Statement.lean

import Mathlib
import Definitions.hex_ef.hex_47.Def_IspL2_Statement
open IspL2

namespace IspL2
theorem onL2 : OnL2 := by sorry
end IspL2
