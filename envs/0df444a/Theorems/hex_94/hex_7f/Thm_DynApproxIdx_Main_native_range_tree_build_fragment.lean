-- Prove2me | Theorems.hex_94.hex_7f.Thm_DynApproxIdx_Main_native_range_tree_build_fragment
-- name    : DynApproxIdx.Main.native_range_tree_build_fragment
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:34:47.128506+00:00
-- url     : https://prove2.me/theorems/947f79ec-e338-55e0-bc98-6c284e423071
-- title:
--   Build a deletion-only orthogonal range tree on the native word RAM
-- statement:
--   A single fixed range-tree build fragment reads an input point bank from the stream in any host containing the fragment. It represents all original point ordinals as live, consumes precisely the point bank, leaves prior output and the stream tail intact, and returns to the instruction after the fragment. For n input points it takes O((n + 1) log(n + 2)) native instructions and nonzero memory cells, including every intermediate state, with O(log(σ + 3)) bits sufficient when σ bounds preprocessing words. The range-tree heap starts empty.
-- source:
--   Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, §8.1, Fact 8.3, p. 44 (PDF p. 46). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_19.hex_46.Def_DynApproxIdx_Main_RangeTreeLiveCalls

theorem DynApproxIdx.Main.native_range_tree_build_fragment :
    DynApproxIdx.Main.RangeTree.LiveCalls.BuildSpec := by
  sorry
