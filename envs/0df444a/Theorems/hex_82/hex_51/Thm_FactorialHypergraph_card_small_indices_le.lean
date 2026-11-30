-- Prove2me | Theorems.hex_82.hex_51.Thm_FactorialHypergraph_card_small_indices_le
-- name    : FactorialHypergraph.card_small_indices_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:42.584254+00:00
-- url     : https://prove2.me/theorems/8251ce5b-93d0-5744-8092-f5a71d26446c
-- title:
--   Factorial Hypergraph: card small indices le
-- statement:
--   The indices `i ≤ N/log N`, which are excluded at the start of the argument.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L569-L596
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L569-L596

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.card_small_indices_le {N : ℕ} (hlog : 100 ≤ Real.log N) :
    (((Finset.Icc 1 N).filter (fun i : ℕ => ¬ ((N : ℝ) / Real.log N < (i : ℝ)))).card : ℝ)
      ≤ 0.01 * (N : ℝ) := by sorry
