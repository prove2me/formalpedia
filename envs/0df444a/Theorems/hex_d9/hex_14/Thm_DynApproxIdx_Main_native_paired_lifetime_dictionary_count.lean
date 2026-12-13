-- Prove2me | Theorems.hex_d9.hex_14.Thm_DynApproxIdx_Main_native_paired_lifetime_dictionary_count
-- name    : DynApproxIdx.Main.native_paired_lifetime_dictionary_count
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T00:14:39.761189+00:00
-- url     : https://prove2.me/theorems/d914a54f-ba08-58ba-a37e-b7848437fedb
-- title:
--   Paired old and new publications add at most their total row count
-- statement:
--   Across a sequence of valid dictionary states, each transition that packs old rows and then new rows increases the count by at most the combined number of those rows. If each pair has at most two rows, n edits increase the count by at most 2*n.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived by induction from native_paired_parse_pack_count_growth.

import Definitions.hex_b3.hex_de.Def_DynApproxIdx_Main_NativePairedLifetimeDictionaryCount
import Theorems.hex_ee.hex_d9.Thm_DynApproxIdx_Main_native_paired_parse_pack_count_growth

namespace DynApproxIdx.Main
open NativePairedLifetimeDictionaryCount NativePairedParsePackCountGrowth OrderedNameTable NumericParsePass

theorem native_paired_lifetime_dictionary_count : NativePairedLifetimeDictionaryCount.Spec := by sorry
end DynApproxIdx.Main
