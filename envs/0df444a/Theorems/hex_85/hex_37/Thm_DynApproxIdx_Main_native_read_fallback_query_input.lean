-- Prove2me | Theorems.hex_85.hex_37.Thm_DynApproxIdx_Main_native_read_fallback_query_input
-- name    : DynApproxIdx.Main.native_read_fallback_query_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:51:43.97661+00:00
-- url     : https://prove2.me/theorems/8537b212-f841-5151-ae29-75ca495eea22
-- title:
--   Read and decode an exact fallback query from the physical residual input
-- statement:
--   The native program loads the live snapshot and scratch addresses, consumes the actual raw pattern, and decodes the four query kinds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackQueryInput

theorem native_read_fallback_query_input : NativeFallbackQueryInput.Spec := by sorry
end DynApproxIdx.Main
