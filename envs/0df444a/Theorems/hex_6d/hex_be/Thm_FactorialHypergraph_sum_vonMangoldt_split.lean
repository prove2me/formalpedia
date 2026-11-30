-- Prove2me | Theorems.hex_6d.hex_be.Thm_FactorialHypergraph_sum_vonMangoldt_split
-- name    : FactorialHypergraph.sum_vonMangoldt_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:56.628648+00:00
-- url     : https://prove2.me/theorems/6dbeb943-5176-5293-8cbf-57f3889edebf
-- title:
--   Factorial Hypergraph: sum von Mangoldt split
-- statement:
--   Splitting the von Mangoldt sum into its prime part and its prime-power part.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L245-L255
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L245-L255

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sum_vonMangoldt_split (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n
      = (∑ p ∈ primesLE N, Real.log p / p)
        + ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n / n := by sorry
