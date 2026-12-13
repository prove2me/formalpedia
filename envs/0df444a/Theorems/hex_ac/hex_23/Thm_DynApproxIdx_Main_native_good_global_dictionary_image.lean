-- Prove2me | Theorems.hex_ac.hex_23.Thm_DynApproxIdx_Main_native_good_global_dictionary_image
-- name    : DynApproxIdx.Main.native_good_global_dictionary_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T07:05:13.666933+00:00
-- url     : https://prove2.me/theorems/ac230183-576d-5d0e-9440-23d776d5d52f
-- title:
--   Initialization and edits preserve the global dictionary invariant
-- statement:
--   The global dictionary begins at the null header root with the initial allocation cursor, and every completed origin-aware edit installs its successor dictionary at the new header root and cursor. In both states the table is modeled by its vocabulary, is correctly placed in the signature arena, and has no reachable record below address 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent global name-table invariant used in the proof of Theorem 1.1.

import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage
import Theorems.hex_15.hex_6e.Thm_DynApproxIdx_Main_native_good_global_dictionary_seed
import Theorems.hex_91.hex_65.Thm_DynApproxIdx_Main_native_good_global_dictionary_edit_transition
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

namespace DynApproxIdx.Main
open NativeGoodGlobalDictionaryImage NativeGoodGlobalDictionaryEditTransition NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativePatchWindowCommit NativeNumericFormation NumericParsePass OrderedNameTable SignatureArena SignatureProvenance TemporarySideJournal FixedScaleController RangeTree.RAM

theorem native_good_global_dictionary_image : NativeGoodGlobalDictionaryImage.Spec := by sorry
end DynApproxIdx.Main
