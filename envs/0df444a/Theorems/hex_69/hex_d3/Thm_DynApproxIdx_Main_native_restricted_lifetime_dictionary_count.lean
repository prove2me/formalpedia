-- Prove2me | Theorems.hex_69.hex_d3.Thm_DynApproxIdx_Main_native_restricted_lifetime_dictionary_count
-- name    : DynApproxIdx.Main.native_restricted_lifetime_dictionary_count
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T00:03:06.907905+00:00
-- url     : https://prove2.me/theorems/69d391fc-2cd0-53cb-ae23-9f25e22bd518
-- title:
--   At most six published rows per edit yield a linear lifetime count
-- statement:
--   Over at most 4*s edits, if each level-zero paired publication packs at most six total rows and each table remains valid, the table count grows by at most 24*s.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the bounded lifetime dictionary count and the operation-count bound in RestrictedSeq.

import Definitions.hex_4a.hex_aa.Def_DynApproxIdx_Main_NativeRestrictedLifetimeDictionaryCount
import Theorems.hex_9a.hex_ed.Thm_DynApproxIdx_Main_native_bounded_lifetime_dictionary_count

namespace DynApproxIdx.Main
open NativeRestrictedLifetimeDictionaryCount NativeBoundedLifetimeDictionaryCount OrderedNameTable NumericParsePass

theorem native_restricted_lifetime_dictionary_count : NativeRestrictedLifetimeDictionaryCount.Spec := by sorry
end DynApproxIdx.Main
