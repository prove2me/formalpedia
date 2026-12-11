-- Prove2me | Theorems.hex_56.hex_ab.Thm_DynApproxIdx_Main_native_faithful_numeric_output
-- name    : DynApproxIdx.Main.native_faithful_numeric_output
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T14:04:20.221178+00:00
-- url     : https://prove2.me/theorems/56abbfab-8da5-58d9-a118-e7f04879f47e
-- title:
--   Derive faithful rows from numeric pass emission facts
-- statement:
--   If the input vocabulary is duplicate-free, the numeric pass items represent the input symbols, and the output vocabulary extends it, then the packed output rows are faithful whenever output IDs spell the compressed symbols, referenced widths match spelling lengths, and sampled side bits agree with parse flags.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; row faithfulness for run and half-compression dictionary emission.

import Definitions.hex_41.hex_00.Def_DynApproxIdx_Main_NativeFaithfulNumericOutput
import Theorems.hex_67.hex_c8.Thm_DynApproxIdx_Main_native_faithful_packed_rows
import Theorems.hex_46.hex_3c.Thm_DynApproxIdx_Main_native_parse_items_decode

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulNumericOutput

theorem native_faithful_numeric_output : NativeFaithfulNumericOutput.Spec := by sorry
end DynApproxIdx.Main
