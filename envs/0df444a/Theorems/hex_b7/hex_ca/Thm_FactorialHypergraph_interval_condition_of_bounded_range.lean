-- Prove2me | Theorems.hex_b7.hex_ca.Thm_FactorialHypergraph_interval_condition_of_bounded_range
-- name    : FactorialHypergraph.interval_condition_of_bounded_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:26.96413+00:00
-- url     : https://prove2.me/theorems/b7ca9464-f923-576e-b3d9-572ad1c47963
-- title:
--   Factorial Hypergraph: interval condition of bounded range
-- statement:
--   **The range `w₂ ≤ max P` of the source is not a restriction.**  If the interval condition
--   holds for `2 ≤ w₁ ≤ w₂ ≤ y` and all primes of `P` are `≤ y`, then it holds for all
--   `2 ≤ w₁ ≤ w₂`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L202-L238
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean#L202-L238

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.interval_condition_of_bounded_range {P : Finset ℕ} {rho : ℕ → ℝ} {C₁ y : ℝ}
    (hC₁ : 0 ≤ C₁) (hPy : ∀ ℓ ∈ P, ((ℓ : ℕ) : ℝ) ≤ y)
    (h : ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ y →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log (w₂ / w₁) + C₁) :
    ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log (w₂ / w₁) + C₁ := by sorry
