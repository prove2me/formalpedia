-- Prove2me | Theorems.hex_d4.hex_f4.Thm_FactorialHypergraph_sum_vonMangoldt_div_ge
-- name    : FactorialHypergraph.sum_vonMangoldt_div_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:17:29.408909+00:00
-- url     : https://prove2.me/theorems/d4f4a654-6cd3-5bf1-a87b-0a2bcf2baeeb
-- title:
--   Factorial Hypergraph: sum von Mangoldt div ge
-- statement:
--   **Mertens' first theorem (lower bound).**  `log N - 1 ≤ ∑_{n ≤ N} Λ(n)/n`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L65-L86
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L65-L86

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_vonMangoldt_div_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n := by sorry
