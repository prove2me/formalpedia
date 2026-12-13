-- Prove2me | Theorems.hex_82.hex_6e.Thm_DynApproxIdx_Main_native_good_prepared_context_edge_vocabulary
-- name    : DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T12:31:07.311741+00:00
-- url     : https://prove2.me/theorems/826e431c-8b7b-5097-adc2-2303d5a51527
-- title:
--   Every selected parse-context edge indexes a symbol in the extended vocabulary
-- statement:
--   For a modeled parse tree whose identifiers belong to an older symbol vocabulary, extend that vocabulary by a prefix extension. If the stored parse sequence is decoded using the extended vocabulary and edge names are its canonical indices, each symbol selected at the left or right parse context is present at the corresponding index of the extended vocabulary. This supplies the vocabulary-membership condition for a prepared patch layout.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale parse-level update construction in Sections 3 and 9; formal vocabulary and parse-context bridge.

import Definitions.hex_c4.hex_69.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabulary

namespace DynApproxIdx.Main
open NativeGoodPreparedContextEdgeVocabulary NativeGoodPreparedDecoderRebase NativeFaithfulExtend NumericParsePass NativeRunBoundaries

theorem native_good_prepared_context_edge_vocabulary : NativeGoodPreparedContextEdgeVocabulary.Spec := by sorry
end DynApproxIdx.Main
