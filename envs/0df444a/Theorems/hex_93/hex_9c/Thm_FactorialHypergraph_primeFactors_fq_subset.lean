-- Prove2me | Theorems.hex_93.hex_9c.Thm_FactorialHypergraph_primeFactors_fq_subset
-- name    : FactorialHypergraph.primeFactors_fq_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:51:56.666057+00:00
-- url     : https://prove2.me/theorems/939c0041-a3c5-4432-9e71-efd95262936c
-- title:
--   Factorial Hypergraph: prime Factors fq subset
-- statement:
--   The Factorial Hypergraph construction uses the prime Factors fq subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L291-L298
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L291-L298

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.primeFactors_fq_subset {N i : ℕ} (hi : i ∈ smoothSet N) :
    (fq i).primeFactors ⊆ primesLE N := by sorry
