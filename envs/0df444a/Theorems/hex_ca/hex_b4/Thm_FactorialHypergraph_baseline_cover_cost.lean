-- Prove2me | Theorems.hex_ca.hex_b4.Thm_FactorialHypergraph_baseline_cover_cost
-- name    : FactorialHypergraph.baseline_cover_cost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:18:52.158792+00:00
-- url     : https://prove2.me/theorems/cab4da15-4e4f-56c8-98d6-8fa01129344e
-- title:
--   Factorial Hypergraph: baseline cover cost
-- statement:
--   UNCONDITIONAL.  **Proposition 2.6** of the manuscript, the singleton baseline
--   `κ(L) ≤ (L-1) log(20 L log L)`.
--
--   The manuscript deduces the required supply of primes in `(L, 20 L log L]` from the prime
--   number theorem; here it is supplied by the unconditional Chebyshev-type bound
--   `prime_supply` of `PrimeSupply.lean`, so this proposition does not depend on
--   `AnalyticInputs`.
--
--   The manuscript writes the bound with the real number `20 L log L`; since the prime supply
--   is stated for the integer ceiling `⌈20 L log L⌉`, the constant obtained here is `21`
--   instead of `20`.  This is the only deviation, and it does not affect any later statement:
--   Proposition 2.6 is not used in the proof of Theorem 1.1.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L468-L544
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L468-L544

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
set_option autoImplicit true
open FactorialHypergraph
open Finset
set_option maxHeartbeats 1000000

theorem FactorialHypergraph.baseline_cover_cost :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      kappa L ≤ ((L : ℝ) - 1) * Real.log (21 * (L : ℝ) * Real.log L) := by sorry
