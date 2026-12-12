-- Prove2me | Theorems.hex_da.hex_c0.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_program_input
-- name    : DynApproxIdx.Main.native_good_canonical_prepared_patch_program_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T14:33:22.189046+00:00
-- url     : https://prove2.me/theorems/dac05c03-f7cd-5935-b09e-0b6a139e9a5f
-- title:
--   Prepared edit execution followed by dual-fringe compiler input
-- statement:
--   For a prepared one-letter edit with sufficient arena and scratch separation, this theorem executes the two pointer stores that select disjoint old/new windows. At the resulting state, any valid physical parse-level layout yields a complete input for the dual-fringe parse-repair compiler.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_f3.hex_4c.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchProgramInput
import Theorems.hex_0e.hex_97.Thm_DynApproxIdx_Main_native_good_canonical_installed_window import Theorems.hex_e3.hex_70.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_input

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchProgramInput DynApproxIdx.Main.NativeGoodCanonicalInstalledWindow DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.RangeTree.RAM

theorem native_good_canonical_prepared_patch_program_input : NativeGoodCanonicalPreparedPatchProgramInput.Spec := by sorry
end DynApproxIdx.Main
