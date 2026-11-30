-- Prove2me | Theorems.hex_6e.hex_7e.Thm_FactorialHypergraph_largePrimeFactor_eighth
-- name    : FactorialHypergraph.largePrimeFactor_eighth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:25.694667+00:00
-- url     : https://prove2.me/theorems/6e7e4fa2-1ba5-47b5-9ff1-81d12db25740
-- title:
--   Factorial Hypergraph: large Prime Factor eighth
-- statement:
--   **CONDITIONAL on `LargePrimeInputs`** (i.e. on `π(y) ≤ 1.02 y/log y`).  Lemma 3.2 with
--   the manuscript's own threshold constant `8`.  This statement is *not* unconditional; see
--   `largePrimeFactor_fortieth` for the unconditional weakening actually used downstream.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L104-L106
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L104-L106

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.largePrimeFactor_eighth (h : LargePrimeInputs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSetC 8 N).card : ℝ) := by sorry
