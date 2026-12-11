-- Prove2me | Theorems.hex_72.hex_be.Thm_DynApproxIdx_Main_native_edit_live_raw_base
-- name    : DynApproxIdx.Main.native_edit_live_raw_base
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:57:22.596371+00:00
-- url     : https://prove2.me/theorems/72beb61a-2394-508a-b091-4508550d3040
-- title:
--   Maintain the exact raw text through a native letter edit
-- statement:
--   The native edit interns the letter or reads its deletion ordinal, splices the live raw tree, and publishes the new root and length. It preserves the exact spelling, name planes, and surrounding live heap.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_92.hex_a1.Def_DynApproxIdx_Main_NativeRawBaseEdit

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawBaseEdit

theorem native_edit_live_raw_base : NativeRawBaseEdit.Spec := by sorry
end DynApproxIdx.Main
