-- Prove2me | Theorems.hex_6c.hex_80.Thm_WeakTree3_global_upper_bound
-- name    : WeakTree3.global_upper_bound
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-10T17:31:49.791546+00:00
-- url     : https://prove2.me/theorems/6c808407-e92e-596b-b849-038830432486
-- title:
--   Milestone 3 - Global upper bound: no longer bad sequence exists
-- statement:
--   For every $n$, if a bounded bad sequence of rooted trees of length $n$ exists, then $n\le 3\cdot2^{48}-8$. This is the global upper bound claimed by the computer-assisted analysis in Sections 3-8 of the Zhihu note; together with Milestone 1 it gives the exact value.
-- source:
--   Mark Giroux, arXiv:2601.19658 (2026), Theorem 8 / Conjecture 10 https://arxiv.org/abs/2601.19658 ; Zhiqiu Cao, Zhihu (2026-12-04) https://zhuanlan.zhihu.com/p/2112118673288839466 ; Dstty/weak-tree3 Lean repository https://github.com/Dstty/weak-tree3

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions

namespace WeakTree3

theorem global_upper_bound
    (n : Nat) (h : ∃ t : Fin n → RootedTree, BoundedBad t) :
    n ≤ 3 * 2^48 - 8 := by
  sorry

end WeakTree3
