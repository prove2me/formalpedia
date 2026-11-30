-- Prove2me | Theorems.hex_9a.hex_a0.Thm_FactorialHypergraph_primeCountingUpper_of_wienerIkehara
-- name    : FactorialHypergraph.primeCountingUpper_of_wienerIkehara
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:47:41.241779+00:00
-- url     : https://prove2.me/theorems/9aa05780-cb13-48b7-b103-e6fc60ffa5fa
-- title:
--   Factorial Hypergraph: prime Counting Upper of wiener Ikehara
-- statement:
--   **CONDITIONAL** on the Wiener–Ikehara Tauberian theorem — and on nothing else: the
--   field `LargePrimeInputs.primeCountingUpper`,
--   `∃ y₀, ∀ y ≥ y₀, #{p ≤ y : p prime} ≤ 1.02 · y / log y`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L340-L344
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L340-L344

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_of_wienerIkehara (hWI : WienerIkeharaTheorem) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y := by sorry
