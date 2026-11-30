-- Prove2me | Theorems.hex_85.hex_43.Thm_FactorialHypergraph_sum_inv_primes_chi5_unconditional
-- name    : FactorialHypergraph.sum_inv_primes_chi5_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:25.498143+00:00
-- url     : https://prove2.me/theorems/85436514-8f56-5c3e-876d-928a97d399c5
-- title:
--   Factorial Hypergraph: sum inv primes chi5 unconditional
-- statement:
--   **The Mertens input of the sieve estimate, proved unconditionally.**  This is the
--   statement previously carried as a consequence of the hypothesis `MertensProgressions`:
--   `∑_{p ≤ N, χ₅(p) = 1} 1/p = (log log N)/2 + O(1)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L604-L650
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L604-L650

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_inv_primes_chi5_unconditional :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
        - Real.log (Real.log N) / 2| ≤ C := by sorry
