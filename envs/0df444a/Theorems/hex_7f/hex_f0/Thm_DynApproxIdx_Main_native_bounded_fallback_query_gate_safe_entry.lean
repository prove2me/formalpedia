-- Prove2me | Theorems.hex_7f.hex_f0.Thm_DynApproxIdx_Main_native_bounded_fallback_query_gate_safe_entry
-- name    : DynApproxIdx.Main.native_bounded_fallback_query_gate_safe_entry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T22:57:08.304147+00:00
-- url     : https://prove2.me/theorems/7ff03143-f784-5402-898c-6197309b132c
-- title:
--   Carry the framed bounded query input through the gate
-- statement:
--   After the rejected-query gate, the bounded query reader and cutoff inputs are valid and the framed snapshot callback is transported to the bounded dispatcher entry.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_d8.hex_34.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateSafeEntry

namespace DynApproxIdx.Main

theorem native_bounded_fallback_query_gate_safe_entry : NativeBoundedFallbackQueryGateSafeEntry.Spec := by sorry

end DynApproxIdx.Main
