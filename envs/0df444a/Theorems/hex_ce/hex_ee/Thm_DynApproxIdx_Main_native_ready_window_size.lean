-- Prove2me | Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size
-- name    : DynApproxIdx.Main.native_ready_window_size
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:59:49.737111+00:00
-- url     : https://prove2.me/theorems/ceee842f-8644-548e-826b-cba44f6593cc
-- title:
--   Ready patch-window size is bounded by its spelling and two boundaries
-- statement:
--   If a patch window is ready, its interior token count is bounded by the length of the spelled text plus the lengths of its two optional boundary fragments.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Follows from the ready window's spelling relation and the definition of the narrow patch window.

import Definitions.hex_3a.hex_d5.Def_DynApproxIdx_Main_NativeReadyWindowSize

namespace DynApproxIdx.Main
open NativeExecutePatchPair NativeRunBoundaries NativeReadyWindowSize NumericParsePass

theorem native_ready_window_size : NativeReadyWindowSize.Spec := by sorry
end DynApproxIdx.Main
