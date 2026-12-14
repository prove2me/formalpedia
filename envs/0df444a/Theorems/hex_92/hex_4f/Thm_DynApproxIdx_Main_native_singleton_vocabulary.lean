-- Prove2me | Theorems.hex_92.hex_4f.Thm_DynApproxIdx_Main_native_singleton_vocabulary
-- name    : DynApproxIdx.Main.native_singleton_vocabulary
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:52:53.657525+00:00
-- url     : https://prove2.me/theorems/924f1b8d-4288-578b-a205-b38af3e891cc
-- title:
--   A canonical singleton parse and its shared interning dictionary
-- statement:
--   For a one-letter text, iterated interning of the letter and its unary powers gives a canonical vocabulary and a table modeling it. Under any half-pass choices this vocabulary gives faithful singleton contexts and sound measured trees for all rows, with the specified names and decoding.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_5e.hex_7a.Def_DynApproxIdx_Main_NativeSingletonVocabulary

namespace DynApproxIdx.Main

theorem native_singleton_vocabulary : NativeSingletonVocabulary.Spec := by sorry

end DynApproxIdx.Main
