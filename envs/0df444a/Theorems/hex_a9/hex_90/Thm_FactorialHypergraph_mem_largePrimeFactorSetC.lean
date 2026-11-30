-- Prove2me | Theorems.hex_a9.hex_90.Thm_FactorialHypergraph_mem_largePrimeFactorSetC
-- name    : FactorialHypergraph.mem_largePrimeFactorSetC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:41:19.552707+00:00
-- url     : https://prove2.me/theorems/a99028d7-5b0d-5893-83cb-659d31d98727
-- title:
--   Factorial Hypergraph: mem large Prime Factor Set C
-- statement:
--   The Factorial Hypergraph construction uses the mem large Prime Factor Set C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L84-L87
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L84-L87

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.mem_largePrimeFactorSetC {c : ℝ} {N i : ℕ} :
    i ∈ largePrimeFactorSetC c N ↔
      (1 ≤ i ∧ i ≤ N) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ (i : ℝ) * Real.log i / c < q := by sorry
