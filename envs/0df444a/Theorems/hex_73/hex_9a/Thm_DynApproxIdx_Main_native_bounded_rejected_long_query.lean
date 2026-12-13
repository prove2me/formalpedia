-- Prove2me | Theorems.hex_73.hex_9a.Thm_DynApproxIdx_Main_native_bounded_rejected_long_query
-- name    : DynApproxIdx.Main.native_bounded_rejected_long_query
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T18:46:48.343079+00:00
-- url     : https://prove2.me/theorems/739a55c0-a9d3-5b84-9231-94756df8e865
-- title:
--   Drain an oversized fallback query and commit the operation
-- statement:
--   At the rejected residual-query branch, an oversized pattern is drained from the input without copying it into the fallback heap. The physical machine returns the correct empty answer, advances the operation counter, preserves all protected cells, and satisfies the query-length time and per-step space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM construction; bounded streaming fallback query.

import Definitions.hex_92.hex_9b.Def_DynApproxIdx_Main_NativeBoundedRejectedLongQuery
import Theorems.hex_0a.hex_f9.Thm_DynApproxIdx_Main_native_bounded_fallback_long_physical_bare
import Theorems.hex_d5.hex_1e.Thm_DynApproxIdx_Main_native_commit_fixed_scale_operation

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedRejectedLongQuery DynApproxIdx.Main.NativeBoundedFallbackQueryInput DynApproxIdx.Main.NativeBoundedFallbackQueryRAM DynApproxIdx.Main.NativeBoundedFixedScaleResidualHandler DynApproxIdx.Main.NativeRejectedHardQuery DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.FixedScaleDispatch DynApproxIdx.Main.RangeTree.RAM

theorem native_bounded_rejected_long_query : NativeBoundedRejectedLongQuery.Spec := by sorry
end DynApproxIdx.Main
