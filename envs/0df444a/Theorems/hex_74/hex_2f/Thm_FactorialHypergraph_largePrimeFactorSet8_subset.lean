-- Prove2me | Theorems.hex_74.hex_2f.Thm_FactorialHypergraph_largePrimeFactorSet8_subset
-- name    : FactorialHypergraph.largePrimeFactorSet8_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:14.522793+00:00
-- url     : https://prove2.me/theorems/742f237d-6405-5d2b-b4e9-4ea7f34cef5f
-- title:
--   Factorial Hypergraph: large Prime Factor Set8 subset
-- statement:
--   The manuscript's threshold implies the one used here.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L109-L111
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L109-L111

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.largePrimeFactorSet8_subset (N : ℕ) :
    largePrimeFactorSetC 8 N ⊆ largePrimeFactorSet N := by sorry
