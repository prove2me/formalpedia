-- Prove2me | Theorems.hex_7d.hex_9e.Thm_DynApproxIdx_Main_native_parse_levels_compiler_plan_no_letter
-- name    : DynApproxIdx.Main.native_parse_levels_compiler_plan_no_letter
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T22:04:34.684229+00:00
-- url     : https://prove2.me/theorems/7d9e3f21-c5f3-5370-90e3-1f3197e1771e
-- title:
--   A non-letter parse image completes a compiled edit plan
-- statement:
--   A strengthened persistent parse image supplies the non-letter key invariant needed by the measured edit compiler. Given the remaining physical compiler conditions and the concrete splice alignment facts, the compiler input can be assembled and used to construct an edit-layer plan aligned with that splice.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_28.hex_43.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanNoLetter

namespace DynApproxIdx.Main
open DynBrooks DirectoryParseRepair FixedScaleController NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsPlanSeed NativeParseLevelsCompilerInputNoLetter NativeNumericFormation NativeEditDirectoryStep NativeExecuteEditLayer NativeFinishEditPatch NativeMeasuredSplice OrderedNameTable RangeTree.RAM MeasuredParseEndpoints

theorem native_parse_levels_compiler_plan_no_letter : NativeParseLevelsCompilerPlanNoLetter.Spec := by sorry
end DynApproxIdx.Main
