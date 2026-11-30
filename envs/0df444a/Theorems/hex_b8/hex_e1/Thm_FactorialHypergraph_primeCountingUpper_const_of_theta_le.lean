-- Prove2me | Theorems.hex_b8.hex_e1.Thm_FactorialHypergraph_primeCountingUpper_const_of_theta_le
-- name    : FactorialHypergraph.primeCountingUpper_const_of_theta_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:36.775521+00:00
-- url     : https://prove2.me/theorems/b8e1d325-aebb-523d-99c3-fec50b279832
-- title:
--   Factorial Hypergraph: prime Counting Upper const of theta le
-- statement:
--   **Natural-number form, general constant.**  If `θ x ≤ c x` eventually and `c < b`,
--   then `#{p ≤ y : p prime} ≤ b y / log y` for all large natural `y`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L179-L188
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L179-L188

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_const_of_theta_le {b c : ℝ} (hc : c < b)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ b * (y : ℝ) / Real.log y := by sorry
