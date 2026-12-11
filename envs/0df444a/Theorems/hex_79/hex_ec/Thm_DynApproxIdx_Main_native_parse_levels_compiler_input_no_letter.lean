-- Prove2me | Theorems.hex_79.hex_ec.Thm_DynApproxIdx_Main_native_parse_levels_compiler_input_no_letter
-- name    : DynApproxIdx.Main.native_parse_levels_compiler_input_no_letter
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T21:58:01.660555+00:00
-- url     : https://prove2.me/theorems/79ec8c4e-3e72-56b1-9dfd-a3b7c20f1d44
-- title:
--   A non-letter parse image completes a compiled edit's source input
-- statement:
--   The physical edit compiler needs bounds, readiness, buffers, and a sound old table, as well as a restriction that old table keys are power or pair labels. When each persistent parse level carries that restriction, its selected level supplies the source-key fact; combining it with the remaining physical compiler facts yields the full directory-repair input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_c2.hex_e2.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInputNoLetter

namespace DynApproxIdx.Main
open DynBrooks DirectoryParseRepair FixedScaleController NativeCompiledParseEdit NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsCompilerInput NativeParseLevelsCompilerInputNoLetter OrderedNameTable NativeMeasuredSplice MeasuredSequence NativeCompanionReplay

theorem native_parse_levels_compiler_input_no_letter : NativeParseLevelsCompilerInputNoLetter.Spec := by sorry
end DynApproxIdx.Main
