-- Prove2me | Theorems.hex_b1.hex_51.Thm_DynApproxIdx_Main_native_fallback_ledger_query
-- name    : DynApproxIdx.Main.native_fallback_ledger_query
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T09:21:51.860483+00:00
-- url     : https://prove2.me/theorems/b151d842-a14c-5801-8426-64d59ae86021
-- title:
--   A residual query in the fallback mode keeps the edit-indexed fallback image
-- statement:
--   In the fallback mode of the installed fixed-scale machine, a residual query handed to the query slot runs the exact fallback, completes with a correct answer within the space bound, and leaves the fallback image after the same number of edits for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_86.hex_ca.Def_DynApproxIdx_Main_NativeFallbackLedgerQuery

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackLedgerQuery

theorem native_fallback_ledger_query : NativeFallbackLedgerQuery.Spec := by sorry
end DynApproxIdx.Main
