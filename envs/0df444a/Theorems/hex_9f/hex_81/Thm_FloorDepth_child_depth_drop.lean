-- Prove2me | Theorems.hex_9f.hex_81.Thm_FloorDepth_child_depth_drop
-- name    : FloorDepth.child_depth_drop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.380199+00:00
-- url     : https://prove2.me/theorems/9f811e95-c2e7-49d6-92e5-69e6c196d3b4
-- title:
--   FloorDepth: Child depth drop
-- statement:
--   Executable depth for floor-child recursion, with monotonicity and exact row-stock transfer. These results retain their stated hypotheses and do not establish the complete fixed-tape multiplication algorithm.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/transfer-proof/recurrence/FloorDepth.lean#L50-L56). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original authorship and assistance credits are retained in the upstream NOTICE and package documentation. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/transfer-proof/recurrence/FloorDepth.lean#L50-L56 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_bb.hex_5b.Def_FloorDepth
set_option autoImplicit true
open FloorDepth

theorem FloorDepth.child_depth_drop (m tmax t e : ℕ) (htmax : tmax < m)
    (ht : t ≤ tmax) (he : m ≤ e) :
    depth m tmax htmax (child m t e) + 1 ≤ depth m tmax htmax e := by sorry
