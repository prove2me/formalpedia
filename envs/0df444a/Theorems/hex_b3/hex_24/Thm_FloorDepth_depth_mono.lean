-- Prove2me | Theorems.hex_b3.hex_24.Thm_FloorDepth_depth_mono
-- name    : FloorDepth.depth_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.380199+00:00
-- url     : https://prove2.me/theorems/b3245cc5-e7fb-4aa1-96f9-439da88b31a1
-- title:
--   FloorDepth: Depth mono
-- statement:
--   Executable depth for floor-child recursion, with monotonicity and exact row-stock transfer. These results retain their stated hypotheses and do not establish the complete fixed-tape multiplication algorithm.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/transfer-proof/recurrence/FloorDepth.lean#L37-L48). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original authorship and assistance credits are retained in the upstream NOTICE and package documentation. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/transfer-proof/recurrence/FloorDepth.lean#L37-L48 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_bb.hex_5b.Def_FloorDepth
set_option autoImplicit true
open FloorDepth

theorem FloorDepth.depth_mono (m t : ℕ) (ht : t < m) : Monotone (depth m t ht) := by sorry
