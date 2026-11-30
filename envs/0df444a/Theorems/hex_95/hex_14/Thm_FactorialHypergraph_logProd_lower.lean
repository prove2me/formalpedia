-- Prove2me | Theorems.hex_95.hex_14.Thm_FactorialHypergraph_logProd_lower
-- name    : FactorialHypergraph.logProd_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:54:34.246366+00:00
-- url     : https://prove2.me/theorems/9514cc92-03c0-5b64-bc2a-d6287c30296b
-- title:
--   Factorial Hypergraph: log Prod lower
-- statement:
--   **Lower bound for `log Q_N`.**  Each `i ∈ E_N` exceeds `N / log N`, so
--   `log f(i) ≥ 2 log N - 2 log log N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L460-L486
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L460-L486

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.logProd_lower {N : ℕ} (hN : 2 ≤ N) (hlog : 0 < Real.log N) :
    ((smoothSet N).card : ℝ) * (2 * Real.log N - 2 * Real.log (Real.log N))
      ≤ ∑ i ∈ smoothSet N, Real.log (fq i) := by sorry
