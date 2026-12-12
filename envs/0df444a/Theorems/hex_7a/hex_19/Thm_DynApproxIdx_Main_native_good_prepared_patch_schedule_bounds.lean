-- Prove2me | Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds
-- name    : DynApproxIdx.Main.native_good_prepared_patch_schedule_bounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T09:06:26.177836+00:00
-- url     : https://prove2.me/theorems/7a19ac03-862e-5b91-aa89-8581c91d3005
-- title:
--   Bound the replacement window at every parse level after a prepared edit
-- statement:
--   For a prepared edit and a sound parse image, propagate the ingress patch through each old measured parse tree. At level $j$, the patch applies between the old and edited represented texts, and its old and new windows have grown by at most $2j$ symbols. These bounds constrain the per-level buffers needed by the RAM repair program.
-- source:
--   Dynamic Approximate Text Indexing, multi-level parsing and local edit propagation.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
import Theorems.hex_10.hex_52.Thm_DynApproxIdx_Main_native_parse_patch_schedule
import Theorems.hex_ed.hex_d4.Thm_DynApproxIdx_Main_native_decode_measured_edit_tree

namespace DynApproxIdx.Main

theorem native_good_prepared_patch_schedule_bounds : NativeGoodPreparedPatchScheduleBounds.Spec := by sorry

end DynApproxIdx.Main
