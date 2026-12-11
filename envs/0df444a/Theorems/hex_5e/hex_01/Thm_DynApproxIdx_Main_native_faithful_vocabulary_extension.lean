-- Prove2me | Theorems.hex_5e.hex_01.Thm_DynApproxIdx_Main_native_faithful_vocabulary_extension
-- name    : DynApproxIdx.Main.native_faithful_vocabulary_extension
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:13:55.444644+00:00
-- url     : https://prove2.me/theorems/5e01bfa1-53b2-5cd3-a147-848f14e93399
-- title:
--   Faithful dictionary entries stay faithful when the vocabulary grows without duplicates
-- statement:
--   With the decoder and namer read from a vocabulary list, entries that are faithful and name symbols of the vocabulary stay faithful for every duplicate-free extension of the vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulExtend

theorem native_faithful_vocabulary_extension : NativeFaithfulExtend.Spec := by sorry
end DynApproxIdx.Main
