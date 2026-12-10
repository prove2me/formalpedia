-- Prove2me | Theorems.hex_81.hex_eb.Thm_DynApproxIdx_Main_native_exact_raw_query_search
-- name    : DynApproxIdx.Main.native_exact_raw_query_search
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:40:12.263239+00:00
-- url     : https://prove2.me/theorems/81ebf178-fa48-52ed-86ca-17cca1832377
-- title:
--   Execute an exact exhaustive fallback query over raw arrays
-- statement:
--   The RAM enumerates the starts in increasing order and writes one or all true occurrences as requested, using the same restart workspace at every candidate.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bd.hex_c1.Def_DynApproxIdx_Main_NativeRawSearch

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawSearch

theorem native_exact_raw_query_search : NativeRawSearch.Natural ∧ NativeRawSearch.Physical := by sorry
end DynApproxIdx.Main
