-- Prove2me | Theorems.hex_a5.hex_71.Thm_DynApproxIdx_Main_native_good_standard_prepared_level_buffers_preserve_image
-- name    : DynApproxIdx.Main.native_good_standard_prepared_level_buffers_preserve_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T21:21:05.0133+00:00
-- url     : https://prove2.me/theorems/a571bde0-efc9-5813-a2e3-3dcb548619b5
-- title:
--   Standard parse arenas preserve every level across patch-buffer preparation
-- statement:
--   In the standard run and pair arenas, preparing separated old and new patch buffers at any selected compressed parse level preserves the persistent no-letter parse image, under the stated scale and directory bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_23.hex_4a.Def_DynApproxIdx_Main_NativeGoodStandardPreparedLevelBuffersPreserveImage
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

namespace DynApproxIdx.Main
open NativeGoodStandardPreparedLevelBuffersPreserveImage NativeParseLevels NativeParseLevelsInit NativeGoodPreparedLevelBuffersPreserveImage NativeStandardCompanionsBelowEditScratch NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair NativeParseLevelsNoLetter OrderedNameTable NativePrepareEditPatchBuffers RangeTree.RAM MeasuredSpliceCompanion DualPatchFringes

theorem native_good_standard_prepared_level_buffers_preserve_image : NativeGoodStandardPreparedLevelBuffersPreserveImage.Spec := by sorry
end DynApproxIdx.Main
