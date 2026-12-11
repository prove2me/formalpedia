-- Prove2me | Theorems.hex_9b.hex_47.Thm_DynApproxIdx_Main_native_parse_levels_compiler_plan_origin_ready
-- name    : DynApproxIdx.Main.native_parse_levels_compiler_plan_origin_ready
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T20:20:37.329808+00:00
-- url     : https://prove2.me/theorems/9b47decf-dfd6-529b-8c5e-95db49870d81
-- title:
--   Compiler plan construction supplies origin-aware parent readiness
-- statement:
--   Compose compiler-input assembly and plan seeding with the stronger provenance-aware parent callback required by origin-carrying replay. The returned plan is aligned with the abstract edit, satisfies the directory guard and bank readiness, and provides ParentReadyAt for the origin-aware edit runner.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_3b.hex_a7.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanOriginReady

namespace DynApproxIdx.Main
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput NativeParseLevelsPlanSeed NativeParseLevelsPlanBankReady NativeParseLevelsCompilerPlanBankReady NativeEditDirectoryStep NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeFinishEditPatch NativeNumericFormation NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin NativeEditLayerBankFrameParentReadyAt DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

theorem native_parse_levels_compiler_plan_origin_ready : DynApproxIdx.Main.NativeParseLevelsCompilerPlanOriginReady.Spec := by sorry
end DynApproxIdx.Main
