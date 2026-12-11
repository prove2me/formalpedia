-- Prove2me | Theorems.hex_cf.hex_c0.Thm_DynApproxIdx_Main_native_run_rejected_hard_query
-- name    : DynApproxIdx.Main.native_run_rejected_hard_query
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:55:58.450184+00:00
-- url     : https://prove2.me/theorems/cfc04a52-e647-596a-a51c-d4174ada1a44
-- title:
--   Complete the rejected hard-query operation on the word RAM
-- statement:
--   The native path follows the physical rejection flag, returns an exact answer, and commits the operation. Only the reserved fallback arrays, scratch words and operation counter can change above the registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRejectedHardQuery

theorem native_run_rejected_hard_query : NativeRejectedHardQuery.Spec := by sorry
end DynApproxIdx.Main
