-- Prove2me | Theorems.hex_6c.hex_65.Thm_FactorialHypergraph_exists_prime_assignment
-- name    : FactorialHypergraph.exists_prime_assignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:13.95218+00:00
-- url     : https://prove2.me/theorems/6c65be3e-36b0-5053-b4e0-99b3859ebeb9
-- title:
--   Factorial Hypergraph: exists prime assignment
-- statement:
--   CONDITIONAL (via the prime-supply input (A1)).  Distinct primes in
--   `(L, 20 L log L]`, avoiding a prescribed set `T` of at most `L` primes, can be assigned
--   injectively to any set `U` of at most `L` indices.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L327-L349
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L327-L349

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

theorem FactorialHypergraph.exists_prime_assignment {L : ℕ} (U T : Finset ℕ)
    (hsupply : 2 * L ≤ (primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊).card)
    (hT : T.card ≤ L) (hU : U.card ≤ L) :
    ∃ r : ℕ → ℕ, (∀ k ∈ U, ∀ l ∈ U, k ≠ l → r k ≠ r l) ∧
      ∀ k ∈ U, r k ∈ primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊ ∧ r k ∉ T := by sorry
