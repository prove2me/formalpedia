-- Prove2me | Theorems.hex_9b.hex_ef.Thm_FactorialHypergraph_dim_anchored_of_interval
-- name    : FactorialHypergraph.dim_anchored_of_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:58.857874+00:00
-- url     : https://prove2.me/theorems/9befa455-6a85-5bb7-9b09-279b31b3a4e9
-- title:
--   Factorial Hypergraph: dim anchored of interval
-- statement:
--   **The anchored dimension hypothesis is redundant.**  For a finite set `P` of primes and a
--   local density with `rho ℓ / ℓ ≤ 1`, the interval form of the dimension-one condition implies
--   the anchored form, with the *same* constant `C₁`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L78-L144
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L78-L144

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.dim_anchored_of_interval {P : Finset ℕ} {rho : ℕ → ℝ} {C₁ : ℝ}
    (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) (hloc : ∀ ℓ ∈ P, rho ℓ / (ℓ : ℝ) ≤ 1)
    (hI : ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log (w₂ / w₁) + C₁) :
    ∀ w : ℝ, 2 ≤ w →
      ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ w), rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log w + C₁ := by sorry
