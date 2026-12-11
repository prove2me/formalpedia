-- Prove2me | Theorems.hex_79.hex_fc.Thm_DynApproxIdx_Main_native_rejected_live_query_ready
-- name    : DynApproxIdx.Main.native_rejected_live_query_ready
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T08:16:56.009963+00:00
-- url     : https://prove2.me/theorems/79fc7eae-2664-5896-8f5a-518377caf069
-- title:
--   A residual query is ready for the fallback on the live raw text
-- statement:
--   On the live raw text of the fallback mode, a residual query with its words delivered and the dispatcher registers set meets the input of the rejected hard query, using the shared configuration frame and the pattern, snapshot and scratch windows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f5.hex_e8.Def_DynApproxIdx_Main_NativeRejectedLiveQuery

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRejectedLiveQuery

theorem native_rejected_live_query_ready : NativeRejectedLiveQuery.Spec := by sorry
end DynApproxIdx.Main
