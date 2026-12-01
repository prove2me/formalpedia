-- Prove2me | Theorems.hex_d2.hex_f7.Thm_CompatibleIntervalTwoResourceFrontierMerge_frontier_merge_correctness
-- name    : CompatibleIntervalTwoResourceFrontierMerge.frontier_merge_correctness
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:30:47.152901+00:00
-- url     : https://prove2.me/theorems/d2f7ec9b-83a8-564f-8eb7-417f425e0838
-- title:
--   Exact linear merge of compatible two-resource interval frontiers
-- statement:
--   For end-time-sorted intervals and a current interval, when k is exactly the prefix whose intervals finish no later than the current start, merge the skip-branch frontier with the compatible-prefix frontier after adding the current interval's two nonnegative weights to the latter. Saturate both branches coordinatewise at the inclusive caps (min(A,x), min(B,y)); do not discard over-cap points. The executable two-pointer merge, equal-first-coordinate maximum collapse, and head-first scan of the reversed list return the exact Pareto frontier. It preserves every threshold query on the saturated candidate union and every query with thresholds at most A,B on the unsaturated union. The declared count includes input visits, cap and merge comparisons, equal-key comparisons, fold and length traversals, record checks, and reversals; it is bounded by 14*(length(skip)+length(compatiblePrefix)+1). Frontier generation and the remainder of the interval DP are excluded; this is not a general Circuit-SAT algorithm and does not preserve solution counts.
-- source:
--   MIG:circuit-sat.md, 2026-11-22 15:05 linear frontier merge; source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Definitions.hex_51.hex_5d.Def_CompatibleIntervalFrontierMerge

theorem CompatibleIntervalTwoResourceFrontierMerge.frontier_merge_correctness : CompatibleIntervalTwoResourceFrontierMerge.FullClaim := by sorry
