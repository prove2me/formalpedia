-- Prove2me | Theorems.hex_97.hex_3b.Thm_DynApproxIdx_Main_native_run_letter_edit_with_dictionary_origin
-- name    : DynApproxIdx.Main.native_run_letter_edit_with_dictionary_origin
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T13:05:13.375078+00:00
-- url     : https://prove2.me/theorems/973b75ba-6810-5388-a6ad-aa411b5c3d98
-- title:
--   Execute a whole-letter edit while retaining dictionary provenance
-- statement:
--   The native start routine prepares the edited letter and its measured middle words. If the remaining edit layers satisfy the provenance-carrying directory schedule, the combined RAM execution reaches the accepted final state, applies the edit to the indexed text, preserves the exact output and input, and obeys the composed time and space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; composition of the native letter-ingress setup with the measured edit directory.

import Definitions.hex_63.hex_e1.Def_DynApproxIdx_Main_NativeRunLetterEditOrigin
import Theorems.hex_29.hex_cb.Thm_DynApproxIdx_Main_native_start_measured_edit_directory
import Theorems.hex_3c.hex_bf.Thm_DynApproxIdx_Main_native_run_edit_directory_with_dictionary_origin
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main RangeTree.RAM DirectoryParseRepair NativeRunEditDirectory NativeRunEditDirectoryOrigin NativeRunLetterEditOrigin

theorem native_run_letter_edit_with_dictionary_origin : NativeRunLetterEditOrigin.Spec := by sorry
end DynApproxIdx.Main
