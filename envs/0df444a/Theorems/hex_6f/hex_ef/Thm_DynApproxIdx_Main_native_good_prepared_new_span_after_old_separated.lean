-- Prove2me | Theorems.hex_6f.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_span_after_old_separated
-- name    : DynApproxIdx.Main.native_good_prepared_new_span_after_old_separated
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:39:30.115184+00:00
-- url     : https://prove2.me/theorems/6fef856a-492f-51ce-a323-0cbe4c5227ae
-- title:
--   Prepared new window remains readable under actual bank separation
-- statement:
--   A prepared new-window source span survives publication of the old side when the fallback source lies above parser scratch and updated parse data, and the actual bank boundary is separated from the old publication interval. The bank limit may extend beyond the end of the serialized source span.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the prepared-window frame and fallback-source floor lemmas for the dynamic approximate text index.

import Definitions.hex_75.hex_39.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOldSeparated
import Theorems.hex_46.hex_9c.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor_shifted
import Theorems.hex_7c.hex_9d.Thm_DynApproxIdx_Main_native_prepared_new_window_separated_span

namespace DynApproxIdx.Main
open NativeGoodPreparedNewSpanAfterOldSeparated NativeGoodPreparedNewSourceFloorShifted NativePreparedNewWindowSeparatedSpan NativeExecutePatchPair NativePatchWindowLoad DualPatchFringes NativeNumericFormation NativeRunBoundaries SignatureArena RangeTree.RAM DynBrooks

theorem native_good_prepared_new_span_after_old_separated : NativeGoodPreparedNewSpanAfterOldSeparated.Spec := by sorry
end DynApproxIdx.Main
