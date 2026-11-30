-- Prove2me | Theorems.hex_98.hex_3f.Thm_FactorialHypergraph_mem_smoothSet
-- name    : FactorialHypergraph.mem_smoothSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:51:04.524442+00:00
-- url     : https://prove2.me/theorems/983f4bb6-59d9-516c-8a45-cc24728494b1
-- title:
--   Factorial Hypergraph: mem smooth Set
-- statement:
--   The Factorial Hypergraph construction uses the mem smooth Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L128-L132
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L128-L132

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.mem_smoothSet {N i : ℕ} :
    i ∈ smoothSet N ↔
      (1 ≤ i ∧ i ≤ N) ∧ (N : ℝ) / Real.log N < (i : ℝ) ∧
        ∀ q : ℕ, q.Prime → q ∣ fq i → q ≤ i := by sorry
