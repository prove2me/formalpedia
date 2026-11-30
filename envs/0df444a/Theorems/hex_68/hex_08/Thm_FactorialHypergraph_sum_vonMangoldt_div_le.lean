-- Prove2me | Theorems.hex_68.hex_08.Thm_FactorialHypergraph_sum_vonMangoldt_div_le
-- name    : FactorialHypergraph.sum_vonMangoldt_div_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:04:14.64265+00:00
-- url     : https://prove2.me/theorems/6808d039-ee01-5ba9-b8f6-eebec7f218a2
-- title:
--   Factorial Hypergraph: sum von Mangoldt div le
-- statement:
--   **Mertens' first theorem (upper bound).**  `∑_{n ≤ N} Λ(n)/n ≤ log N + (log 4 + 4)`.
--   This is elementary: it uses only `∑_{n ≤ N} log n ≤ N log N`, the identity
--   `∑_{n ≤ N} log n = ∑_{d ≤ N} Λ(d) ⌊N/d⌋` and Chebyshev's bound.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L120-L152
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L120-L152

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n
      ≤ Real.log N + (Real.log 4 + 4) := by sorry
