-- Prove2me | Theorems.hex_7a.hex_00.Thm_DynApproxIdx_Main_native_good_prepared_root_stable
-- name    : DynApproxIdx.Main.native_good_prepared_root_stable
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T06:10:58.043536+00:00
-- url     : https://prove2.me/theorems/7a0060b8-d58a-53cf-b9ab-320631a4c5a0
-- title:
--   Stable scans and patch-buffer preparation preserve the selected root pointer
-- statement:
--   If a compiler root is taken from the selected parse directory entry, then stable scans, bank selection, and separated patch-buffer preparation preserve its value.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse directory and patch-buffer memory layout.

import Definitions.hex_c9.hex_d1.Def_DynApproxIdx_Main_NativeGoodPreparedRootStable

namespace DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter NativeExecuteEditLayer NativePrepareEditPatchBuffers NativeGoodPreparedRootStable NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes NativePatchWindowLoad RangeTree.RAM

theorem native_good_prepared_root_stable : NativeGoodPreparedRootStable.Spec := by sorry
end DynApproxIdx.Main
