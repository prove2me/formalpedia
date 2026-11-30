-- Prove2me | Theorems.hex_92.hex_f1.Thm_FactorialHypergraph_fq_mono
-- name    : FactorialHypergraph.fq_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:26.148532+00:00
-- url     : https://prove2.me/theorems/92f17da2-1018-5897-8fb9-8be17703788e
-- title:
--   Factorial Hypergraph: fq mono
-- statement:
--   The Factorial Hypergraph construction uses the fq mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L146-L149
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L146-L149

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.fq_mono {i j : ℕ} (h : i ≤ j) : fq i ≤ fq j := by sorry
