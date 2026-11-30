-- Prove2me | Theorems.hex_56.hex_24.Thm_FactorialHypergraph_dimension_condition_interval
-- name    : FactorialHypergraph.dimension_condition_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:01.710056+00:00
-- url     : https://prove2.me/theorems/5624bd64-2116-5149-8066-1dede5899a06
-- title:
--   Factorial Hypergraph: dimension condition interval
-- statement:
--   **Unconditional dimension condition (κ = 1), interval form** — the conventional
--   Axiom 2′ of the sieve literature.  Uniformly for every finite set `P` of primes and all
--   `2 ≤ w₁ ≤ w₂`,
--
--     `∑_{ℓ ∈ P, w₁ < ℓ ≤ w₂} ρ(ℓ) log ℓ / ℓ ≤ log (w₂/w₁) + C₁`.
--
--   Unlike the anchored form `dimension_condition` (its special case `w₁ = 2`, up to the value
--   of the constant), this bounds the *local* dimension of the sieve on every dyadic range, and
--   it is what the fundamental lemma of sieve theory actually assumes.  Its proof needs the
--   two-sided Mertens estimate: the upper bound `mertensRoots_upper_div_p` at `w₂` and the
--   lower bound `mertensRoots_lower` at `w₁`, both unconditional.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L85-L152
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean#L85-L152

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.dimension_condition_interval :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ P : Finset ℕ, (∀ ℓ ∈ P, Nat.Prime ℓ) → ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ)
        ≤ Real.log (w₂ / w₁) + C₁ := by sorry
