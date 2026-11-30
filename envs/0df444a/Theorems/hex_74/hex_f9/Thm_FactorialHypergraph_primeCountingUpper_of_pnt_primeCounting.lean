-- Prove2me | Theorems.hex_74.hex_f9.Thm_FactorialHypergraph_primeCountingUpper_of_pnt_primeCounting
-- name    : FactorialHypergraph.primeCountingUpper_of_pnt_primeCounting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:19.35358+00:00
-- url     : https://prove2.me/theorems/74f9c8bb-ab0b-5578-8c2a-6f1356b42e77
-- title:
--   Factorial Hypergraph: prime Counting Upper of pnt prime Counting
-- statement:
--   **CONDITIONAL** on the Prime Number Theorem in the `π`-form
--   `π(x) log x / x → 1`: the field `LargePrimeInputs.primeCountingUpper`.  (Here no
--   Chebyshev function is needed at all.)
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L376-L391
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L376-L391

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_of_pnt_primeCounting
    (h : Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ) * Real.log x / x) atTop (nhds 1)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y := by sorry
