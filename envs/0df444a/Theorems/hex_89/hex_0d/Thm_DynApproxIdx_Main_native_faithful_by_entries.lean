-- Prove2me | Theorems.hex_89.hex_0d.Thm_DynApproxIdx_Main_native_faithful_by_entries
-- name    : DynApproxIdx.Main.native_faithful_by_entries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:11:28.25614+00:00
-- url     : https://prove2.me/theorems/890def17-385c-5a0b-891c-38a471a9e97d
-- title:
--   A level's dictionary has faithful parse contexts exactly when each entry does
-- statement:
--   The faithfulness of the parse contexts of a level's dictionary tree holds exactly when every entry of the flattened dictionary satisfies the entry condition: its name is fixed by the decoder and namer, its width record matches the spelling length, and its flag matches the parse flag.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_0b.hex_0f.Def_DynApproxIdx_Main_NativeFaithfulEntries

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulEntries

theorem native_faithful_by_entries : NativeFaithfulEntries.Spec := by sorry
end DynApproxIdx.Main
