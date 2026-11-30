-- Prove2me | Theorems.hex_a2.hex_f5.Thm_FactorialHypergraph_abs_sum_inv_primes_sub_loglog_le
-- name    : FactorialHypergraph.abs_sum_inv_primes_sub_loglog_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:22:18.635594+00:00
-- url     : https://prove2.me/theorems/a2f5c96e-24ce-5ccf-a334-58df88262b9b
-- title:
--   Factorial Hypergraph: abs sum inv primes sub loglog le
-- statement:
--   **Mertens' second theorem.**  `∑_{p ≤ N} 1/p = log log N + O(1)`, unconditionally.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L482-L581
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L482-L581

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.abs_sum_inv_primes_sub_loglog_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      |(∑ p ∈ primesLE N, (1 : ℝ) / p) - Real.log (Real.log N)| ≤ C := by sorry
