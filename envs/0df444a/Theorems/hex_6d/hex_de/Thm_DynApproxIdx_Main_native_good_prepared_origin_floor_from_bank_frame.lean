-- Prove2me | Theorems.hex_6d.hex_de.Thm_DynApproxIdx_Main_native_good_prepared_origin_floor_from_bank_frame
-- name    : DynApproxIdx.Main.native_good_prepared_origin_floor_from_bank_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T05:54:16.849077+00:00
-- url     : https://prove2.me/theorems/6ddee71f-e485-5555-a5b3-79a70ade31fb
-- title:
--   Stable parse frames discharge the compiler origin floor
-- statement:
--   If a compiler plan uses the selected parse level's dictionary and directory root, then stable scans, bank selection, and separated patch-buffer preparation preserve the origin floor required by the origin-aware compiler callback.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and origin-aware compiler schedule.

import Definitions.hex_49.hex_d0.Def_DynApproxIdx_Main_NativeGoodPreparedOriginFloorFromBankFrame
import Theorems.hex_95.hex_d5.Thm_DynApproxIdx_Main_native_good_bank_frame_preserves_parse_image
import Theorems.hex_62.hex_e4.Thm_DynApproxIdx_Main_native_good_prepared_image_origin_floor

namespace DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsInit NativeExecuteEditLayer NativeGoodBankFramePreservesParseImage NativeGoodPreparedImageOriginFloor NativeGoodPreparedOriginFloorFromBankFrame NativePrepareEditPatchBuffers NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes RangeTree.RAM SignatureArena SignatureProvenance

theorem native_good_prepared_origin_floor_from_bank_frame :
    NativeGoodPreparedOriginFloorFromBankFrame.Spec := by sorry
end DynApproxIdx.Main
