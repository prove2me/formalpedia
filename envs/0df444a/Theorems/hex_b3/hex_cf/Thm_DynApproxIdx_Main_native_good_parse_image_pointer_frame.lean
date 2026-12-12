-- Prove2me | Theorems.hex_b3.hex_cf.Thm_DynApproxIdx_Main_native_good_parse_image_pointer_frame
-- name    : DynApproxIdx.Main.native_good_parse_image_pointer_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T15:19:38.342243+00:00
-- url     : https://prove2.me/theorems/b3cf890c-08bd-564d-9402-3e5af7fcaba9
-- title:
--   Install patch-window pointers without disturbing the parse image
-- statement:
--   The old and new patch-window pointers occupy cells 149 and 150. A standard parse image stores its directory from address 160 onward and its companion records at or above the arena limit. When that limit is at least 160, installing the pointers preserves all parse-image memory and hence the non-letter parse invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_47.hex_c8.Def_DynApproxIdx_Main_NativeGoodParseImagePointerFrame
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodParseImagePointerFrame DynApproxIdx.Main.NativeGoodParseImageMemoryFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DualPatchFringes RangeTree.RAM

theorem native_good_parse_image_pointer_frame : NativeGoodParseImagePointerFrame.Spec := by sorry
end DynApproxIdx.Main
