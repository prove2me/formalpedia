-- Prove2me | Theorems.hex_cf.hex_27.Thm_FactorialHypergraph_chi5_prime_sum_bounded
-- name    : FactorialHypergraph.chi5_prime_sum_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:02.913937+00:00
-- url     : https://prove2.me/theorems/cf27b5c3-34cf-59da-8024-bf04dd117fc5
-- title:
--   Factorial Hypergraph: chi5 prime sum bounded
-- statement:
--   The character-twisted prime sum `∑_{p ≤ N} χ₅(p) log p / p` is bounded.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L275-L308
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L275-L308

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.chi5_prime_sum_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |∑ p ∈ primesLE N, chi5 p * Real.log p / p| ≤ C := by sorry
