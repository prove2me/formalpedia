-- Prove2me | Theorems.hex_bc.hex_b9.Thm_DynApproxIdx_Main_native_oversized_fallback_skip
-- name    : DynApproxIdx.Main.native_oversized_fallback_skip
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T16:41:15.305774+00:00
-- url     : https://prove2.me/theorems/bcb9a828-cf09-5015-9f02-a78ba0b18523
-- title:
--   The fallback skips search and returns empty for oversized patterns
-- statement:
--   When the query parser has consumed a pattern longer than the maximum length that can match the current text under its Hamming or edit mode, the fallback handler follows the oversized flag to an empty branch. This branch skips the snapshot search, emits no output, and its answer is the empty occurrence list.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query handling and length bounds for approximate occurrences.

import Definitions.hex_c8.hex_38.Def_DynApproxIdx_Main_NativeOversizedFallbackSkip

namespace DynApproxIdx.Main
theorem native_oversized_fallback_skip : NativeOversizedFallbackSkip.Spec := by sorry
end DynApproxIdx.Main
