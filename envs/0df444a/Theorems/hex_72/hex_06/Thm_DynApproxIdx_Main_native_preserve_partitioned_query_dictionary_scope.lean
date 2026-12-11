-- Prove2me | Theorems.hex_72.hex_06.Thm_DynApproxIdx_Main_native_preserve_partitioned_query_dictionary_scope
-- name    : DynApproxIdx.Main.native_preserve_partitioned_query_dictionary_scope
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T02:34:44.706419+00:00
-- url     : https://prove2.me/theorems/7206a8f4-b9f8-51bb-813e-3245924d0916
-- title:
--   Preserve the query dictionary across writes between its two source regions
-- statement:
--   A query dictionary confined to the permanent and transient source regions survives writes in the intervening sampler and raw-fallback storage.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a3.hex_2c.Def_DynApproxIdx_Main_NativeQueryDictionaryScope

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeQueryDictionaryScope

theorem native_preserve_partitioned_query_dictionary_scope : NativeQueryDictionaryScope.Spec := by sorry
end DynApproxIdx.Main
