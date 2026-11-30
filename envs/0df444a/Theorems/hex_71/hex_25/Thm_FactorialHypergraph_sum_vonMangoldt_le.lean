-- Prove2me | Theorems.hex_71.hex_25.Thm_FactorialHypergraph_sum_vonMangoldt_le
-- name    : FactorialHypergraph.sum_vonMangoldt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:47:08.043685+00:00
-- url     : https://prove2.me/theorems/7125c07a-8d7f-5ed4-a7e7-2b7d8ff37ffe
-- title:
--   Factorial Hypergraph: sum von Mangoldt le
-- statement:
--   Chebyshev's upper bound in the form `∑_{n ≤ N} Λ(n) ≤ (log 4 + 4) N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L111-L115
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L111-L115

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_vonMangoldt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ (Real.log 4 + 4) * N := by sorry
