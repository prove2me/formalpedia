-- Prove2me | Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
-- name    : FactorialHypergraph.mem_primesLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:48:15.368054+00:00
-- url     : https://prove2.me/theorems/6777988c-7765-5e35-a16b-435c28360a82
-- title:
--   Factorial Hypergraph: mem primes LE
-- statement:
--   The Factorial Hypergraph construction uses the mem primes LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L96-L97
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L96-L97

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mem_primesLE {n p : ℕ} : p ∈ primesLE n ↔ p ≤ n ∧ p.Prime := by sorry
