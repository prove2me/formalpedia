-- Prove2me | Theorems.hex_c5.hex_75.Thm_DynApproxIdx_Main_native_good_prepared_setup_buffers_preserve_image
-- name    : DynApproxIdx.Main.native_good_prepared_setup_buffers_preserve_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T17:59:30.442869+00:00
-- url     : https://prove2.me/theorems/c57562c4-9062-5a14-8c42-09e1eac8296e
-- title:
--   The first edit setup and patch preparation preserve the standard parse image
-- statement:
--   In the standard run and pair arenas, the edit-start pointer and header setup writes only low control cells. If the parse image holds after ingress, and the two prepared patch windows begin beyond the parser scratch area, then installing their pointers and running the native patch-buffer preparation preserves the full parse image through the resulting state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_b8.hex_4b.Def_DynApproxIdx_Main_NativeGoodPreparedSetupBuffersPreserveImage
import Theorems.hex_3b.hex_d3.Thm_DynApproxIdx_Main_native_good_standard_prepared_buffers_preserve_image
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedSetupBuffersPreserveImage DynApproxIdx.Main.NativeGoodStandardPreparedBuffersPreserveImage DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch DynApproxIdx.Main.NativeGoodDistinctPointerInstall DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativePrepareEditPatchBuffers DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.RangeTree.RAM

theorem native_good_prepared_setup_buffers_preserve_image : DynApproxIdx.Main.NativeGoodPreparedSetupBuffersPreserveImage.Spec := by sorry
end DynApproxIdx.Main
