-- Prove2me | Theorems.hex_7b.hex_71.Thm_DynApproxIdx_Main_native_faithful_emitted_row
-- name    : DynApproxIdx.Main.native_faithful_emitted_row
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:29:24.712945+00:00
-- url     : https://prove2.me/theorems/7b7139c9-6e7b-575c-a21c-5e8f903743be
-- title:
--   An emitted row is faithful when its name, widths and side bit match its symbol
-- statement:
--   For a duplicate-free vocabulary, an emitted row of the replacement dictionary has a faithful entry when its name decodes to the symbol its item stands for, the width plane holds the spelling lengths of the names the item refers to, and its side bit is the parse flag of its symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_27.hex_e6.Def_DynApproxIdx_Main_NativeFaithfulRow

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulRow

theorem native_faithful_emitted_row : NativeFaithfulRow.Spec := by sorry
end DynApproxIdx.Main
