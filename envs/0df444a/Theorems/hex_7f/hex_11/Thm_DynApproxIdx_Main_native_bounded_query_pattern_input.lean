-- Prove2me | Theorems.hex_7f.hex_11.Thm_DynApproxIdx_Main_native_bounded_query_pattern_input
-- name    : DynApproxIdx.Main.native_bounded_query_pattern_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T16:36:22.989593+00:00
-- url     : https://prove2.me/theorems/7f117dfc-0811-5adb-bf76-be2f1be4aa29
-- title:
--   Compute a mode-aware cutoff and handle long patterns in bounded space
-- statement:
--   For a query with its encoded kind, text length, and k already in registers, the RAM computes the query-kind cutoff and streams the pattern through the bounded-buffer parser. Hamming patterns are buffered only up to the text length; edit patterns only up to text length plus k. Oversized patterns are drained without a pattern-sized heap range. The input contract requires a destination range only on the short branch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query-mode decoding and bounded query input for the fixed-scale index.

import Definitions.hex_2e.hex_02.Def_DynApproxIdx_Main_NativeBoundedQueryPatternInput

namespace DynApproxIdx.Main
theorem native_bounded_query_pattern_input : NativeBoundedQueryPatternInput.Spec := by sorry
end DynApproxIdx.Main
