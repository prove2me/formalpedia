-- Prove2me | Theorems.hex_ab.hex_06.Thm_FactorialHypergraph_sum_Icc_divisors_swap
-- name    : FactorialHypergraph.sum_Icc_divisors_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:56:50.105258+00:00
-- url     : https://prove2.me/theorems/ab060a66-d518-5bf4-977e-3708296dd8a3
-- title:
--   Factorial Hypergraph: sum Icc divisors swap
-- statement:
--   **Dirichlet's divisor swap.**  For any `g : ℕ → ℕ → ℝ`,
--   `∑_{n ≤ N} ∑_{d ∣ n} g d (n/d) = ∑_{d ≤ N} ∑_{m ≤ N/d} g d m`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L32-L95
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L32-L95

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_Icc_divisors_swap (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d (n / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), g d m := by sorry
