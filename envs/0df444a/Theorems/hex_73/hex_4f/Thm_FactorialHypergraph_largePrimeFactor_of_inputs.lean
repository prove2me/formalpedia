-- Prove2me | Theorems.hex_73.hex_4f.Thm_FactorialHypergraph_largePrimeFactor_of_inputs
-- name    : FactorialHypergraph.largePrimeFactor_of_inputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:52:39.962417+00:00
-- url     : https://prove2.me/theorems/734f998a-ddde-428e-b102-75711b9eef67
-- title:
--   Factorial Hypergraph: large Prime Factor of inputs
-- statement:
--   **CONDITIONAL on `LargePrimeInputs`.**  The analytic input (A2), i.e. the field
--   `AnalyticInputs.largePrimeFactor`, in the form used in this development (threshold
--   constant `40`; see `largePrimeFactorSet`).  It follows from the manuscript's own form,
--   since raising the threshold constant only enlarges the counted set.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L724-L728
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L724-L728

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.largePrimeFactor_of_inputs (h : LargePrimeInputs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) := by sorry
