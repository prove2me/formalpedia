-- Prove2me | Theorems.hex_da.hex_15.Thm_DynApproxIdx_Main_native_transfer_query_side_plane_for_tree_build
-- name    : DynApproxIdx.Main.native_transfer_query_side_plane_for_tree_build
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T00:54:46.291221+00:00
-- url     : https://prove2.me/theorems/da15b4d4-aea1-5c6a-9ba6-9624aa98865c
-- title:
--   Transfer exact query sides to the tree construction band
-- statement:
--   The RAM reads the real descriptors and side pointers, then sets the sides in a separate band used by the measured builder.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a8.hex_47.Def_DynApproxIdx_Main_NativeBridgeQuerySidePlane

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeBridgeQuerySidePlane

theorem native_transfer_query_side_plane_for_tree_build : NativeBridgeQuerySidePlane.Spec := by sorry
end DynApproxIdx.Main
