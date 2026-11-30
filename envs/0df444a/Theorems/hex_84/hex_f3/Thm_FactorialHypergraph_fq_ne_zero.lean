-- Prove2me | Theorems.hex_84.hex_f3.Thm_FactorialHypergraph_fq_ne_zero
-- name    : FactorialHypergraph.fq_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:12.560148+00:00
-- url     : https://prove2.me/theorems/84f355a5-d2a8-5031-aded-d1ff806b55a5
-- title:
--   Factorial Hypergraph: fq ne zero
-- statement:
--   The Factorial Hypergraph construction uses the fq ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L144-L144
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L144-L144

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.fq_ne_zero (i : ℕ) : fq i ≠ 0 := by sorry
