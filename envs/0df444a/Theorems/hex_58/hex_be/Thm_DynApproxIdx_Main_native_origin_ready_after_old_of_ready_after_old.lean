-- Prove2me | Theorems.hex_58.hex_be.Thm_DynApproxIdx_Main_native_origin_ready_after_old_of_ready_after_old
-- name    : DynApproxIdx.Main.native_origin_ready_after_old_of_ready_after_old
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T05:26:24.613536+00:00
-- url     : https://prove2.me/theorems/58bec336-82c4-5dd3-800d-207a9ef3a117
-- title:
--   Ordinary new-window readiness implies provenance-aware readiness
-- statement:
--   If the new patch window is ready after every old-window publication and memory frame, the stronger callback that additionally supplies an old-dictionary provenance fact follows immediately. The provenance fact is unused in the conclusion, which is exactly the same readiness, capacity, and separation guarantee.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The origin-aware paired patch execution interface for the dynamic approximate text index.

import Definitions.hex_8a.hex_32.Def_DynApproxIdx_Main_NativeOriginReadyAfterOldOfReadyAfterOld

namespace DynApproxIdx.Main
open NativeOriginReadyAfterOldOfReadyAfterOld NativeExecutePatchPair NativeExecutePatchPairOrigin

theorem native_origin_ready_after_old_of_ready_after_old : NativeOriginReadyAfterOldOfReadyAfterOld.Spec := by sorry
end DynApproxIdx.Main
