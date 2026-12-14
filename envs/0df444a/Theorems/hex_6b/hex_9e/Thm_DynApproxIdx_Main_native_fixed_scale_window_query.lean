-- Prove2me | Theorems.hex_6b.hex_9e.Thm_DynApproxIdx_Main_native_fixed_scale_window_query
-- name    : DynApproxIdx.Main.native_fixed_scale_window_query
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:32:18.227813+00:00
-- url     : https://prove2.me/theorems/6b9e3afd-bbbe-5632-9887-1e6b18d363bd
-- title:
--   Fixed-scale RAM search and output for a bounded range of starts
-- statement:
--   Suppose the text and pattern have valid parse directories, the query header contains their lengths and kind, and the workspace and word bounds hold. For a residual query with
--   $$k<|P|,\qquad |T|\le |P|+3k,$$
--   one fixed RAM program reads the saved arguments and reports a correct answer for each of the four query kinds. The trace preserves input, the coin cursor and protected memory. Its execution time and number of occupied cells at every prefix satisfy the stated bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_04.hex_61.Def_DynApproxIdx_Main_NativeFixedScaleWindowQuery

namespace DynApproxIdx.Main

theorem native_fixed_scale_window_query : NativeFixedScaleWindowQuery.Spec := by sorry

end DynApproxIdx.Main
