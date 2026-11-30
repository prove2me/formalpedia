-- Prove2me | Theorems.hex_63.hex_76.Thm_FactorialHypergraph_primeCountingUpper_log4
-- name    : FactorialHypergraph.primeCountingUpper_log4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:10:32.12577+00:00
-- url     : https://prove2.me/theorems/63761453-c283-44cb-a742-715e8fe08ebd
-- title:
--   Factorial Hypergraph: prime Counting Upper log4
-- statement:
--   **UNCONDITIONAL.**  `#{p ≤ y : p prime} ≤ 1.3863 · y / log y` for all large `y`.
--   The constant `1.3863` is a value *strictly greater* than `log 4 = 1.38629…`; mathlib's
--   Chebyshev input is `θ(x) ≤ (log 4) x`, and the passage from `θ` to `π` yields only
--   `log 4 + ε` for an arbitrary `ε > 0`, so the exact coefficient `log 4` is **not** claimed
--   for `π`.  In any case the constant is *not* below `1.02`, which is precisely why the
--   manuscript's constant `8` in Lemma 3.2 remains conditional.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L210-L220
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L210-L220

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.primeCountingUpper_log4 :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.3863 * (y : ℝ) / Real.log y := by sorry
