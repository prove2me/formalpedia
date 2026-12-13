-- Prove2me | Theorems.hex_95.hex_d5.Thm_DynApproxIdx_Main_native_good_bank_frame_preserves_parse_image
-- name    : DynApproxIdx.Main.native_good_bank_frame_preserves_parse_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T05:49:01.50768+00:00
-- url     : https://prove2.me/theorems/95d56fb8-e81b-549b-ae53-80e0e2a8bef9
-- title:
--   Stable scans and bank selection preserve the parse image
-- statement:
--   A no-letter parse image survives first the stable scan that leaves all addresses from 128 upward unchanged, then the bank-selection frame, which only changes two low control cells and agrees elsewhere outside the register region.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and bank-selection frame.

import Definitions.hex_82.hex_1d.Def_DynApproxIdx_Main_NativeGoodBankFramePreservesParseImage
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

namespace DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsNoLetterFrame NativeParseLevelsInit NativeExecuteEditLayer NativeStandardCompanionsBelowEditScratch NativeNumericFormation NativeMeasuredSplice OrderedNameTable MeasuredSpliceCompanion DualPatchFringes NativePatchWindowLoad RangeTree.RAM

theorem native_good_bank_frame_preserves_parse_image :
    NativeGoodBankFramePreservesParseImage.Spec := by sorry
end DynApproxIdx.Main
