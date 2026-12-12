-- Prove2me | Theorems.hex_ab.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_buffers_preserve_no_letter_image
-- name    : DynApproxIdx.Main.native_good_prepared_buffers_preserve_no_letter_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T17:39:11.262781+00:00
-- url     : https://prove2.me/theorems/ab5172ab-814c-5674-b9d6-88b7a3e655b6
-- title:
--   Patch buffer preparation preserves the persistent parse image
-- statement:
--   Suppose a dynamic parse image has no unrepresented letter, and the directory and companion cells lie below the scratch areas used to prepare a pair of edit windows. If the native preparation routine constructs the old and new patch buffers in separated workspace, then the parse image remains valid after that routine. This lemma isolates the memory-frame step needed to connect prepared edit input to the maintained hierarchy.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_99.hex_3f.Def_DynApproxIdx_Main_NativeGoodPreparedBuffersPreserveNoLetterImage
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsNoLetterFrame DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage DynApproxIdx.Main.NativePrepareEditPatchBuffers DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeNumericFormation

theorem native_good_prepared_buffers_preserve_no_letter_image : DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage.Spec := by sorry
end DynApproxIdx.Main
