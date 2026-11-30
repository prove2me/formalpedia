-- Prove2me | Theorems.hex_6c.hex_c6.Thm_FactorialHypergraph_primeCountingUpper_two
-- name    : FactorialHypergraph.primeCountingUpper_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:11.212253+00:00
-- url     : https://prove2.me/theorems/6cc6c0c7-c2ce-500f-9916-993225dd9288
-- title:
--   Factorial Hypergraph: prime Counting Upper two
-- statement:
--   **UNCONDITIONAL, with a safe explicit constant.**  `#{p ≤ y : p prime} ≤ 2 · y / log y`
--   for all large `y`.
--
--   This is the form used downstream (see `largePrimeFactor_fortieth`).  It is deliberately
--   stated with the round constant `κ = 2` rather than with `log 4 = 1.38629…`: mathlib's
--   Chebyshev input is `θ(x) ≤ (log 4) x`, and the passage from `θ` to `π` costs an
--   arbitrarily small but positive amount, so no *exact* coefficient `log 4` is claimed for
--   `π`; any constant `> log 4` is available, and `2` leaves a wide margin.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L230-L240
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L230-L240

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_two :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 2 * (y : ℝ) / Real.log y := by sorry
