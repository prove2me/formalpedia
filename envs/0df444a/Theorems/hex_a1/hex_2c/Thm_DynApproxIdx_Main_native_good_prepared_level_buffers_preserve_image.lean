-- Prove2me | Theorems.hex_a1.hex_2c.Thm_DynApproxIdx_Main_native_good_prepared_level_buffers_preserve_image
-- name    : DynApproxIdx.Main.native_good_prepared_level_buffers_preserve_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T21:14:45.858596+00:00
-- url     : https://prove2.me/theorems/a12c6dbf-f6f8-525e-bcc3-23dae9e9ded2
-- title:
--   Prepared patch buffers preserve every level of the no-letter parse image
-- statement:
--   If an edit's old and new physical patch buffers are prepared at a selected compressed parse level, the persistent directory and companion planes still represent the same no-letter parse image, under the stated separation bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_36.hex_3c.Def_DynApproxIdx_Main_NativeGoodPreparedLevelBuffersPreserveImage

namespace DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsNoLetterFrame NativeGoodPreparedLevelBuffersPreserveImage NativePrepareEditPatchBuffers NativeMeasuredSplice MeasuredSpliceCompanion OrderedNameTable DualPatchFringes NativeEditFringes NativeNumericFormation RangeTree.RAM

theorem native_good_prepared_level_buffers_preserve_image : NativeGoodPreparedLevelBuffersPreserveImage.Spec := by sorry
end DynApproxIdx.Main
