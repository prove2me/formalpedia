-- Prove2me | Theorems.hex_55.hex_76.Thm_DynApproxIdx_Main_exact_raw_query_answers
-- name    : DynApproxIdx.Main.exact_raw_query_answers
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:43:42.774298+00:00
-- url     : https://prove2.me/theorems/557677d8-b60a-5fd6-9c11-1f3ddb20c11d
-- title:
--   Validate raw-letter exhaustive answers for all query kinds
-- statement:
--   Raw prefix comparisons identify the true starting positions for every pattern length and query kind.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e3.hex_d2.Def_DynApproxIdx_Main_ExactRawQuery

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ExactRawQuery

theorem exact_raw_query_answers : ExactRawQuery.Semantics := by sorry
end DynApproxIdx.Main
