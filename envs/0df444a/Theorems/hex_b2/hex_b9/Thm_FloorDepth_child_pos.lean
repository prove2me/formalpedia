-- Prove2me | Theorems.hex_b2.hex_b9.Thm_FloorDepth_child_pos
-- name    : FloorDepth.child_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.380199+00:00
-- url     : https://prove2.me/theorems/b2b9e373-8513-42c0-81b6-4badc93f7eb3
-- title:
--   FloorDepth: Child pos
-- statement:
--   Executable depth for floor-child recursion, with monotonicity and exact row-stock transfer. These results retain their stated hypotheses and do not establish the complete fixed-tape multiplication algorithm.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/transfer-proof/recurrence/FloorDepth.lean#L18-L19). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original authorship and assistance credits are retained in the upstream NOTICE and package documentation. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/transfer-proof/recurrence/FloorDepth.lean#L18-L19 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_bb.hex_5b.Def_FloorDepth
set_option autoImplicit true
open FloorDepth

theorem FloorDepth.child_pos (m t e : ℕ) (hm : 0 < m) (ht : 0 < t) (he : m ≤ e) :
    0 < child m t e := by sorry
