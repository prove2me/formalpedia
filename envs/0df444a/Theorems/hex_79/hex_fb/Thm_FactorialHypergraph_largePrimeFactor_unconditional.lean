-- Prove2me | Theorems.hex_79.hex_fb.Thm_FactorialHypergraph_largePrimeFactor_unconditional
-- name    : FactorialHypergraph.largePrimeFactor_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:36.618935+00:00
-- url     : https://prove2.me/theorems/79fb87b4-4011-47db-b52a-6b2a454b9686
-- title:
--   Factorial Hypergraph: large Prime Factor unconditional
-- statement:
--   Retained name for `largePrimeFactor_fortieth` (the threshold constant is `40`).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L109-L111
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L109-L111

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.largePrimeFactor_unconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) := by sorry
