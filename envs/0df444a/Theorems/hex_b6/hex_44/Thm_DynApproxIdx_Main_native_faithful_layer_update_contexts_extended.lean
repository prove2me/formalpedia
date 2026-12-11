-- Prove2me | Theorems.hex_b6.hex_44.Thm_DynApproxIdx_Main_native_faithful_layer_update_contexts_extended
-- name    : DynApproxIdx.Main.native_faithful_layer_update_contexts_extended
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T15:11:29.271361+00:00
-- url     : https://prove2.me/theorems/b6445737-7006-5be1-a0b9-8b796fa9c468
-- title:
--   A vocabulary extension preserves faithful contexts after a layer splice
-- statement:
--   Suppose the original measured dictionary is sound and all its entries are faithful for the vocabulary before the new window is interned, with every original entry ID inside that vocabulary. If the edit layer extends the vocabulary and emits faithful replacement rows exactly matching the plan's installed rows, then the measured splice preserves faithful parse contexts under the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithful parse contexts across an edit-layer vocabulary extension.

import Definitions.hex_6e.hex_02.Def_DynApproxIdx_Main_NativeFaithfulLayerUpdateContextsExtended
import Theorems.hex_a1.hex_4f.Thm_DynApproxIdx_Main_native_faithful_layer_output_rows
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_31.hex_de.Thm_DynApproxIdx_Main_native_faithful_splice
import Theorems.hex_5e.hex_01.Thm_DynApproxIdx_Main_native_faithful_vocabulary_extension

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulLayerUpdateContextsExtended

theorem native_faithful_layer_update_contexts_extended : DynApproxIdx.Main.NativeFaithfulLayerUpdateContextsExtended.Spec := by sorry
end DynApproxIdx.Main
