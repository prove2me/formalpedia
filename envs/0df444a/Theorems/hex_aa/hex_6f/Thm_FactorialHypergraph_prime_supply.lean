-- Prove2me | Theorems.hex_aa.hex_6f.Thm_FactorialHypergraph_prime_supply
-- name    : FactorialHypergraph.prime_supply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:52:58.553256+00:00
-- url     : https://prove2.me/theorems/aa6fd1e6-2cd2-5484-9d98-e8ee17b2476b
-- title:
--   Factorial Hypergraph: prime supply
-- statement:
--   **The analytic input (A1) of the manuscript, proved unconditionally.**
--   For all sufficiently large `L` there are at least `2L` primes in `(L, ⌈20 L log L⌉]`.
--
--   The manuscript deduces this from the prime number theorem; the proof given here uses only
--   the elementary Chebyshev-type lower bound `chebyshev_log_lower`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L116-L222
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean#L116-L222

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
open FactorialHypergraph
open Finset
set_option maxHeartbeats 1000000

theorem FactorialHypergraph.prime_supply :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      2 * L ≤ (primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊).card := by sorry
