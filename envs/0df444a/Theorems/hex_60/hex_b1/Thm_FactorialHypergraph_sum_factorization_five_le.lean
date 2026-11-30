-- Prove2me | Theorems.hex_60.hex_b1.Thm_FactorialHypergraph_sum_factorization_five_le
-- name    : FactorialHypergraph.sum_factorization_five_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:50.460377+00:00
-- url     : https://prove2.me/theorems/60b11584-a7f7-57c2-ab3f-3be5d2be3144
-- title:
--   Factorial Hypergraph: sum factorization five le
-- statement:
--   `25 ∤ f(i)`, so the multiplicity of `5` in `∏_{i ∈ E} f(i)` is at most `#E`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L259-L269
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L259-L269

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_factorization_five_le (E : Finset ℕ) :
    ∑ i ∈ E, (fq i).factorization 5 ≤ E.card := by sorry
