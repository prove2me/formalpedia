-- Prove2me | Theorems.hex_c0.hex_78.Thm_CuiWangWei2026_amm_counterexample
-- name    : CuiWangWei2026.amm_counterexample
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:41.554238+00:00
-- url     : https://prove2.me/theorems/c078166b-3d04-52bc-93ed-6c8d3827a249
-- title:
--   Weighted-coverage counterexamples for m >= n + 5 (cited from AMM26)
-- statement:
--   For n >= 3 and m >= n + 5 there is a weighted-coverage instance with no complete EFX allocation. The paper cites this as Theorem 1.3 of Akrami, Mackenzie, Mayorov, Mehlhorn, Srinivas, Suzuki and Weidenbach.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Section 1, cited [AMM26, Theorem 1.3]

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem amm_counterexample (n m : ℕ) (hn : 3 ≤ n) (hm : n + 5 ≤ m) :
    ∃ v : Valuations n m, IsWeightedCoverage v ∧ ¬ HasCompleteEFX v := by
  sorry

end CuiWangWei2026
