-- Prove2me | Theorems.hex_8c.hex_0a.Thm_FactorialHypergraph_abs_primeLogSum_sub_log_le
-- name    : FactorialHypergraph.abs_primeLogSum_sub_log_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:16:57.480336+00:00
-- url     : https://prove2.me/theorems/8c0a86cb-db0d-4a02-b74f-b5d270d0369d
-- title:
--   Factorial Hypergraph: abs prime Log Sum sub log le
-- statement:
--   **Mertens' first theorem for primes, two-sided.**  `∑_{p ≤ N} log p/p = log N + O(1)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L227-L243
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L227-L243

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.abs_primeLogSum_sub_log_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → |primeLogSum N - Real.log N| ≤ C := by sorry
