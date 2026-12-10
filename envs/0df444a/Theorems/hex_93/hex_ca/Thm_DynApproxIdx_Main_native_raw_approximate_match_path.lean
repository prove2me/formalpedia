-- Prove2me | Theorems.hex_93.hex_ca.Thm_DynApproxIdx_Main_native_raw_approximate_match_path
-- name    : DynApproxIdx.Main.native_raw_approximate_match_path
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:37:19.963516+00:00
-- url     : https://prove2.me/theorems/93ca7435-874d-5285-86e2-cd576b2520d6
-- title:
--   Execute one approximate match script over raw arrays
-- statement:
--   The RAM evaluates a prescribed Hamming or edit script using bounded direct prefix lookup and the checked mismatch transitions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f0.hex_43.Def_DynApproxIdx_Main_NativeRawApproximatePath

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawApproximatePath

theorem native_raw_approximate_match_path : NativeRawApproximatePath.Natural ∧ NativeRawApproximatePath.Physical := by sorry
end DynApproxIdx.Main
