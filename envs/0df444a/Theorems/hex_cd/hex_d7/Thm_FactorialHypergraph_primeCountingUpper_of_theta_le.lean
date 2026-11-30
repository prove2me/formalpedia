-- Prove2me | Theorems.hex_cd.hex_d7.Thm_FactorialHypergraph_primeCountingUpper_of_theta_le
-- name    : FactorialHypergraph.primeCountingUpper_of_theta_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:53:44.958053+00:00
-- url     : https://prove2.me/theorems/cdd7f663-2fa1-5e02-a26c-6ddd46b926e4
-- title:
--   Factorial Hypergraph: prime Counting Upper of theta le
-- statement:
--   **The field `LargePrimeInputs.primeCountingUpper`, verbatim, from the missing
--   estimate (M).**  Everything except the hypothesis `hθ` is proved unconditionally.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L192-L196
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L192-L196

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_of_theta_le {c : ℝ} (hc : c < 1.02)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y := by sorry
