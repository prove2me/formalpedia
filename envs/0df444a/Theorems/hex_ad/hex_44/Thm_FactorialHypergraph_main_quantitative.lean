-- Prove2me | Theorems.hex_ad.hex_44.Thm_FactorialHypergraph_main_quantitative
-- name    : FactorialHypergraph.main_quantitative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:14.070316+00:00
-- url     : https://prove2.me/theorems/ad446af0-5ae1-5447-b740-12782284623e
-- title:
--   Factorial Hypergraph: main quantitative
-- statement:
--   CONDITIONAL.  **Theorem 1.2** of the manuscript (quantitative form of the auxiliary
--   problem), as a cardinality statement for the filtered `Finset` `goodSet L`:  for an
--   absolute `η > 0` and all large `L`, at least `X^η / (100 log L)` integers
--   `n ∈ (2·L!, X]`, `X = (L+1)!`, are `L`-rough and have `n - k!` composite for all
--   `1 ≤ k ≤ L`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L761-L781
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L761-L781

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.main_quantitative (h : AnalyticInputs) :
    ∃ η : ℝ, 0 < η ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      ((L + 1).factorial : ℝ) ^ η / (100 * Real.log L) ≤ ((goodSet L).card : ℝ) := by sorry
