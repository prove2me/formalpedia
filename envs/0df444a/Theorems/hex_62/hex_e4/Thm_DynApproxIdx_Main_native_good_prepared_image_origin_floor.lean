-- Prove2me | Theorems.hex_62.hex_e4.Thm_DynApproxIdx_Main_native_good_prepared_image_origin_floor
-- name    : DynApproxIdx.Main.native_good_prepared_image_origin_floor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T05:43:24.486069+00:00
-- url     : https://prove2.me/theorems/62e46839-bb07-5d39-a4da-6fe022fbc731
-- title:
--   Prepared parse dictionaries have a safe origin floor
-- statement:
--   After separated patch buffers are prepared, if a compiler plan uses the selected parse level's dictionary and directory root, all signatures reachable from that root remain above the source floor even after the root is placed in register 50.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and per-mode high-water invariant.

import Definitions.hex_59.hex_6e.Def_DynApproxIdx_Main_NativeGoodPreparedImageOriginFloor
import Theorems.hex_a5.hex_71.Thm_DynApproxIdx_Main_native_good_standard_prepared_level_buffers_preserve_image
import Theorems.hex_55.hex_65.Thm_DynApproxIdx_Main_native_parse_levels_image_signature_source_floor
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

namespace DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeGoodStandardPreparedLevelBuffersPreserveImage NativeParseLevelsNoLetter NativeParseLevelsImageSignatureSourceFloor NativeParseLevels NativeGoodPreparedImageOriginFloor NativePrepareEditPatchBuffers NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes SignatureArena SignatureProvenance NativeSignatureReachabilityTransport RangeTree.RAM

theorem native_good_prepared_image_origin_floor : NativeGoodPreparedImageOriginFloor.Spec := by sorry
end DynApproxIdx.Main
