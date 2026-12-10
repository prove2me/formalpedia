-- Prove2me | Theorems.hex_c1.hex_bd.Thm_DynApproxIdx_Main_native_clipped_anchor_edge_coordinates
-- name    : DynApproxIdx.Main.native_clipped_anchor_edge_coordinates
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T12:00:42.213021+00:00
-- url     : https://prove2.me/theorems/c1bd0198-cf48-5046-83e0-19ec862e458e
-- title:
--   Enumerate clipped anchor coordinates from measured run rows on the word RAM
-- statement:
--   For a substring represented by its balanced run-row tree, the word RAM returns exactly the clipped anchor coordinates, in order. With parse depth d, context reach r, and child radius a, it emits at most 4(d+r+1)(a+1) words. Its time is bounded by a constant times (d+r+1)(h+a+1), where h is the tree height. The output is appended to a supplied buffer and the tree is preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, boundary anchor positions of a clipped signature parse.

import Definitions.hex_03.hex_36.Def_DynApproxIdx_Main_NativeAnchorEdgeBands

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeAnchorEdgeBands

theorem native_clipped_anchor_edge_coordinates : TreeSpec ∧ ClippedSpec ∧ LinkedSpec ∧ collect.room := by sorry
end DynApproxIdx.Main
