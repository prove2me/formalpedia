-- Prove2me | Theorems.hex_a0.hex_7a.Thm_FactorialHypergraph_sum_inv_primes_chi5
-- name    : FactorialHypergraph.sum_inv_primes_chi5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:19.077256+00:00
-- url     : https://prove2.me/theorems/a07ae0c7-b17c-57c6-9527-f88028019ab5
-- title:
--   Factorial Hypergraph: sum inv primes chi5
-- statement:
--   **The Mertens input is unconditional.**  `FactorialHypergraph/MertensSecond.lean` proves
--   `sum_inv_primes_chi5_unconditional`, i.e. exactly the statement above with no hypothesis, by
--   an elementary argument (Mertens' first theorem in both directions, the elementary bound
--   `|∑_{n ≤ N} χ₅(n)Λ(n)/n| ≤ C`, and summation by parts).  Consequently the hypothesis
--   `MertensProgressions` is **no longer used anywhere** in the development: it is kept only as a
--   record of what the manuscript's proof appeals to, and the sieve estimate (A3) now depends on
--   the sieve theorem `UpperBoundSieveDimOne` alone.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Mertens.lean#L117-L121
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Mertens.lean#L117-L121

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_inv_primes_chi5 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
        - Real.log (Real.log N) / 2| ≤ C := by sorry
