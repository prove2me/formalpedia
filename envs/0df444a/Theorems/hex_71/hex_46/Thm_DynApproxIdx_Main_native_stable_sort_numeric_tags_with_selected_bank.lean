-- Prove2me | Theorems.hex_71.hex_46.Thm_DynApproxIdx_Main_native_stable_sort_numeric_tags_with_selected_bank
-- name    : DynApproxIdx.Main.native_stable_sort_numeric_tags_with_selected_bank
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:34:00.949018+00:00
-- url     : https://prove2.me/theorems/7146bce9-1986-58bb-bcae-20b65c4bbf5e
-- title:
--   Keep the exact stable rank order through tag projection
-- statement:
--   The numeric sorter materializes the exact stable order and retains the actual selected rank-bank pointer through projection.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_2d.Def_DynApproxIdx_Main_NativeStableNumericBank

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeStableNumericBank

theorem native_stable_sort_numeric_tags_with_selected_bank : NativeStableNumericBank.Spec := by sorry
end DynApproxIdx.Main
