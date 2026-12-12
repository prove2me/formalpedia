-- Prove2me | Theorems.hex_4e.hex_65.Thm_DynApproxIdx_Main_native_good_empty_compiler_mode_input
-- name    : DynApproxIdx.Main.native_good_empty_compiler_mode_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T16:35:56.576515+00:00
-- url     : https://prove2.me/theorems/4e65953a-41a8-506b-9b41-d6b25c1a2efb
-- title:
--   Switch from fallback storage to the parse arena for first repair
-- statement:
--   After the prepared first edit, the shared size header still names the separately sized fallback arena. Redirecting the old and new window controls and restoring the parse arena size leaves the empty parse image intact. The parse image and prepared controls then construct the first dual-fringe compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_9e.hex_47.Def_DynApproxIdx_Main_NativeGoodEmptyCompilerModeInput
import Theorems.hex_67.hex_4c.Thm_DynApproxIdx_Main_native_good_distinct_patch_windows
import Theorems.hex_fc.hex_6f.Thm_DynApproxIdx_Main_native_good_distinct_pointer_install
import Theorems.hex_b3.hex_cf.Thm_DynApproxIdx_Main_native_good_parse_image_pointer_frame
import Theorems.hex_22.hex_bd.Thm_DynApproxIdx_Main_native_good_parse_image_header_update_frame
import Theorems.hex_e0.hex_d7.Thm_DynApproxIdx_Main_native_good_canonical_prepared_empty_context_input

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodEmptyCompilerModeInput DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeGoodDistinctPatchWindows DynApproxIdx.Main.NativeGoodDistinctPointerInstall DynApproxIdx.Main.NativeGoodParseImagePointerFrame DynApproxIdx.Main.NativeGoodParseImageHeaderUpdateFrame DynApproxIdx.Main.NativeGoodCanonicalPreparedEmptyContextInput DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.PreparedParseContexts RangeTree.RAM

theorem native_good_empty_compiler_mode_input :
    NativeGoodEmptyCompilerModeInput.Spec := by sorry
end DynApproxIdx.Main
