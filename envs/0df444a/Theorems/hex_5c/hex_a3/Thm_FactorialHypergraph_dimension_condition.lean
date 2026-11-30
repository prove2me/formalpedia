-- Prove2me | Theorems.hex_5c.hex_a3.Thm_FactorialHypergraph_dimension_condition
-- name    : FactorialHypergraph.dimension_condition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:45.814215+00:00
-- url     : https://prove2.me/theorems/5ca3b541-81a8-52da-896a-20894350ee19
-- title:
--   Factorial Hypergraph: dimension condition
-- statement:
--   **Unconditional dimension condition (κ = 1).**  Uniformly for every finite set `P` of
--   primes and every `w ≥ 2`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L28-L71
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L28-L71

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.dimension_condition :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ P : Finset ℕ, (∀ ℓ ∈ P, Nat.Prime ℓ) → ∀ w : ℝ, 2 ≤ w →
      ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ w), (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ)
        ≤ Real.log w + C₁ := by sorry
