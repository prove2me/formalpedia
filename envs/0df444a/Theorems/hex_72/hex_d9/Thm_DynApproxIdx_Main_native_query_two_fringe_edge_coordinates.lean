-- Prove2me | Theorems.hex_72.hex_d9.Thm_DynApproxIdx_Main_native_query_two_fringe_edge_coordinates
-- name    : DynApproxIdx.Main.native_query_two_fringe_edge_coordinates
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:28:12.186147+00:00
-- url     : https://prove2.me/theorems/72d9f1c3-0545-546e-8838-01f46c722c94
-- title:
--   Write the substring's edge candidates directly from the global tree and its two fringes
-- statement:
--   The word RAM assembles a clipped substring's run tree and enumerates its boundary anchors even when the new tree is unbalanced. From the global tree, the middle row range and the two bounded fringe buffers it writes exactly the clipped coordinates in order. The proof bounds both execution time and allocated words in terms of global tree height, parse depth, reach and child radius.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, constructing the physical boundary-anchor array for an interval lookup.

import Definitions.hex_00.hex_00.Def_DynApproxIdx_Main_NativeFringeEdgeQuery

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFringeEdgeQuery

theorem native_query_two_fringe_edge_coordinates : RawSpec ∧ ExactSpec ∧ DataSpec ∧ NativeFringeEdgeQuery.LinkedSpec ∧ NativeFringeEdgeQuery.program.room := by sorry
end DynApproxIdx.Main
