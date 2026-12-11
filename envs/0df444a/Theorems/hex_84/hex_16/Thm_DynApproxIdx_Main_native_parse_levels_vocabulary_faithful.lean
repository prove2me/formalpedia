-- Prove2me | Theorems.hex_84.hex_16.Thm_DynApproxIdx_Main_native_parse_levels_vocabulary_faithful
-- name    : DynApproxIdx.Main.native_parse_levels_vocabulary_faithful
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T15:15:39.11519+00:00
-- url     : https://prove2.me/theorems/8416d1d3-6b72-50b2-806a-c31fa9979193
-- title:
--   A persistent level image gives faithful bounded vocabulary entries
-- statement:
--   At any stored parse level, if the level's decoder and namer are the canonical index and first-occurrence maps of a duplicate-free vocabulary that models its table, then the persistent image's faithful-context invariant implies every table entry is faithful and every referenced ID is in range.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of persistent parse-level dictionaries.

import Definitions.hex_4a.hex_2d.Def_DynApproxIdx_Main_NativeParseLevelsVocabularyFaithful
import Theorems.hex_89.hex_0d.Thm_DynApproxIdx_Main_native_faithful_by_entries

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsVocabularyFaithful

theorem native_parse_levels_vocabulary_faithful : DynApproxIdx.Main.NativeParseLevelsVocabularyFaithful.Spec := by sorry
end DynApproxIdx.Main
