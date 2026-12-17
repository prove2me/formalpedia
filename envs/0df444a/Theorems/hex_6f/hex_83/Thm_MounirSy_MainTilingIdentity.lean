-- Prove2me | Theorems.hex_6f.hex_83.Thm_MounirSy_MainTilingIdentity
-- name    : MounirSy.MainTilingIdentity
-- status  : Open
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:32:55.907539+00:00
-- url     : https://prove2.me/theorems/6f8335e3-d7bd-5d1e-bd88-db8c628aa25d
-- title:
--   Fault-free L-tetromino tilings equal three-column binary array counts
-- statement:
--   Count tilings of a four-row rectangle by L-tetrominoes with no vertical fault. Count binary grids of width three in which each cell agrees with at most half of its orthogonal neighbors. The tiling model is adapted from Open Math Agents under Apache 2.0.
--
--   For every integer $n\ge4$, the number of fault-free L-tetromino tilings of a $4\times 2n$ rectangle equals the number of admissible $(n-1)\times3$ binary arrays. The equality is for the full array count, without division by two.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/008-tiling-bridge/TilingBridge.lean#L2751-L2752

import Definitions.hex_0e.hex_51.Def_MounirSy_MajorityRecurrence
import Definitions.hex_72.hex_d9.Def_MounirSy_TilingIdentity

open MajorityArrays OMA.S_oeis_a084481

theorem MounirSy.MainTilingIdentity (n : ℕ) (hn : 3 < n) : tilingCount n = rawCount (n-1) := by sorry
