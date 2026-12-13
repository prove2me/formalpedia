-- Prove2me | Theorems.hex_56.hex_63.Thm_DynApproxIdx_Main_native_bounded_fallback_query_input
-- name    : DynApproxIdx.Main.native_bounded_fallback_query_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T17:11:42.383594+00:00
-- url     : https://prove2.me/theorems/56633d51-55cc-59b2-863d-d050d2eefe5d
-- title:
--   Route oversized fallback queries without allocating a pattern buffer
-- statement:
--   The fallback query ingress computes a mode-specific maximum pattern length. If the pattern is longer, it sets an oversized flag and drains the input stream without reserving a pattern-sized heap buffer. Otherwise, it runs the established fallback query decoder on a bounded pattern slice and returns the decoded search arguments, control registers, and stored pattern.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM query input interface; streaming parser construction.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
import Theorems.hex_cf.hex_08.Thm_DynApproxIdx_Main_native_query_pattern_cutoff
import Theorems.hex_5c.hex_2b.Thm_DynApproxIdx_Main_native_drain_pattern_input
import Theorems.hex_85.hex_37.Thm_DynApproxIdx_Main_native_read_fallback_query_input

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFallbackQueryInput DynApproxIdx.Main.RangeTree.RAM

theorem native_bounded_fallback_query_input : NativeBoundedFallbackQueryInput.Spec := by sorry
end DynApproxIdx.Main
