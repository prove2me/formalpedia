-- Prove2me | Theorems.hex_cc.hex_5c.Thm_DynApproxIdx_Main_native_range_tree_erase_report_fragments
-- name    : DynApproxIdx.Main.native_range_tree_erase_report_fragments
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:46:54.568549+00:00
-- url     : https://prove2.me/theorems/cc5cb0f5-b117-5917-9d48-1c57f2386c86
-- title:
--   Delete live points and report rectangles on the native word RAM
-- statement:
--   Given the range-tree representation of a live subset of the original point ordinals, the fixed erase fragment deletes a currently live ordinal in O(log²(n + 2)) native instructions. The fixed report fragment outputs each live ordinal in an inclusive rectangle exactly once in O(log²(n + 2) + output) native instructions. Duplicate coordinates are allowed and inverted rectangles report nothing. Each fragment consumes only its supplied argument words, preserves the unread tail and existing output, and returns to its host. Queries preserve the range-tree heap throughout. Deletions write only along the deleted point’s catalog path and cannot increase heap support. Both fragments use at most the 128 register and scratch words in addition to the initial storage. A constant times log(σ + 3) bits suffices for each call, with σ bounding input and argument words.
-- source:
--   Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, §8.1, Fact 8.3, p. 44 (PDF p. 46). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_19.hex_46.Def_DynApproxIdx_Main_RangeTreeLiveCalls

theorem DynApproxIdx.Main.native_range_tree_erase_report_fragments :
    DynApproxIdx.Main.RangeTree.LiveCalls.EraseSpec ∧ DynApproxIdx.Main.RangeTree.LiveCalls.ReportSpec := by
  sorry
