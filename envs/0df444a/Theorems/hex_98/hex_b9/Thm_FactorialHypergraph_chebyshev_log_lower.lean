-- Prove2me | Theorems.hex_98.hex_b9.Thm_FactorialHypergraph_chebyshev_log_lower
-- name    : FactorialHypergraph.chebyshev_log_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:45:44.392888+00:00
-- url     : https://prove2.me/theorems/98b90c55-7326-5c69-8817-b3fe897d873e
-- title:
--   Factorial Hypergraph: chebyshev log lower
-- statement:
--   **Chebyshev-type lower bound**, logarithmic form:
--   `n log 4 < log n + π(2n) log(2n)` for `n ≥ 4`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L65-L83
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L65-L83

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.chebyshev_log_lower {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 4 < Real.log n + (piCard (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by sorry
