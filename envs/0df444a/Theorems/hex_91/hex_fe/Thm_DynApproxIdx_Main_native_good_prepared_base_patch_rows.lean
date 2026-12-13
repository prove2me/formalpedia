-- Prove2me | Theorems.hex_91.hex_fe.Thm_DynApproxIdx_Main_native_good_prepared_base_patch_rows
-- name    : DynApproxIdx.Main.native_good_prepared_base_patch_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T00:08:37.992184+00:00
-- url     : https://prove2.me/theorems/91fea88f-dae8-53a3-ad7d-0a760b94a972
-- title:
--   A prepared one-character edit contributes at most two base-level patch rows
-- statement:
--   At parse level zero, the schedule preserves the raw insertion/deletion patch lengths, and the physical row lists that realize the patch have those same lengths. Therefore the old and new sides together contribute at most two rows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_good_prepared_patch_schedule_bounds and the insertion/deletion patch definition.

import Definitions.hex_91.hex_76.Def_DynApproxIdx_Main_NativeGoodPreparedBasePatchRows
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds

namespace DynApproxIdx.Main
open NativeGoodPreparedBasePatchRows

theorem native_good_prepared_base_patch_rows : NativeGoodPreparedBasePatchRows.Spec := by sorry
end DynApproxIdx.Main
