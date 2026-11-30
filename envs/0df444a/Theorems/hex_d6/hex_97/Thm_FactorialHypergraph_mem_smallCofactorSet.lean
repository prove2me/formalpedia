-- Prove2me | Theorems.hex_d6.hex_97.Thm_FactorialHypergraph_mem_smallCofactorSet
-- name    : FactorialHypergraph.mem_smallCofactorSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:18:42.42642+00:00
-- url     : https://prove2.me/theorems/d6979b2d-0e47-41f4-bc3e-31b88609511d
-- title:
--   Factorial Hypergraph: mem small Cofactor Set
-- statement:
--   The Factorial Hypergraph construction uses the mem small Cofactor Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L114-L118
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L114-L118

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.mem_smallCofactorSet {α : ℝ} {L i : ℕ} :
    i ∈ smallCofactorSet α L ↔
      (1 ≤ i ∧ i ≤ L) ∧
        ∃ m q : ℕ, q.Prime ∧ fq i = m * q ∧ (m : ℝ) ≤ (L : ℝ) ^ α ∧ L < q := by sorry
