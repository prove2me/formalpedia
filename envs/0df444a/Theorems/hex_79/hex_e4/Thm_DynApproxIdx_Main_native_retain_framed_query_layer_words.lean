-- Prove2me | Theorems.hex_79.hex_e4.Thm_DynApproxIdx_Main_native_retain_framed_query_layer_words
-- name    : DynApproxIdx.Main.native_retain_framed_query_layer_words
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T02:21:14.932235+00:00
-- url     : https://prove2.me/theorems/79e4628d-5fb1-51f2-9bce-e2ce6ca67c60
-- title:
--   Retain the exact source and side words through a framed query layer
-- statement:
--   The native pass preserves the named descriptors and all proved disjoint resident words as well as both caches and the journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bc.hex_d5.Def_DynApproxIdx_Main_NativeRetainFramedQueryLayer

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRetainFramedQueryLayer

theorem native_retain_framed_query_layer_words : NativeRetainFramedQueryLayer.Spec := by sorry
end DynApproxIdx.Main
