-- Prove2me | Theorems.hex_66.hex_fe.Thm_FactorialHypergraph_sum_log_ge
-- name    : FactorialHypergraph.sum_log_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:17:29.182127+00:00
-- url     : https://prove2.me/theorems/66fe9a9d-bd2c-51de-a909-9985eb0519d3
-- title:
--   Factorial Hypergraph: sum log ge
-- statement:
--   `N log N - N ≤ ∑_{n ≤ N} log n`, by induction, using `log (1 + 1/N) ≤ 1/N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L35-L60
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L35-L60

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_log_ge (N : ℕ) :
    (N : ℝ) * Real.log N - N ≤ ∑ n ∈ Finset.Icc 1 N, Real.log n := by sorry
