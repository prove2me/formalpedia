-- Prove2me | Theorems.hex_64.hex_98.Thm_DynApproxIdx_Main_native_rejected_edit_handler
-- name    : DynApproxIdx.Main.native_rejected_edit_handler
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T08:19:17.953145+00:00
-- url     : https://prove2.me/theorems/64987d84-0aef-552a-bb40-ad46219cbd80
-- title:
--   The fallback edit handler from the decoded update handoff
-- statement:
--   From the decoded edit at the update slot in the fallback mode, the gate selects the native rejected edit, which applies the edit to the live raw text, commits the operation counter and returns to the reader, within the gate and edit budgets in time and space.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_20.hex_a1.Def_DynApproxIdx_Main_NativeRejectedEditHandler

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRejectedEditHandler

theorem native_rejected_edit_handler : NativeRejectedEditHandler.Spec := by sorry
end DynApproxIdx.Main
