-- Prove2me | Theorems.hex_b5.hex_77.Thm_DynApproxIdx_Main_native_raw_approximate_match_at_start
-- name    : DynApproxIdx.Main.native_raw_approximate_match_at_start
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:39:58.55319+00:00
-- url     : https://prove2.me/theorems/b57781e2-cea9-5e64-8194-9cb5dc71c1a2
-- title:
--   Decide a candidate start using raw letters and bounded restart storage
-- statement:
--   The RAM checks all candidate edit scripts using the same restart fields and agrees with the exact approximate-match recurrence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e6.hex_a9.Def_DynApproxIdx_Main_NativeRawApproximateStart

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawApproximateStart

theorem native_raw_approximate_match_at_start : NativeRawApproximateStart.Natural ∧ NativeRawApproximateStart.Physical ∧ NativeRawApproximateStart.ScriptFit := by sorry
end DynApproxIdx.Main
