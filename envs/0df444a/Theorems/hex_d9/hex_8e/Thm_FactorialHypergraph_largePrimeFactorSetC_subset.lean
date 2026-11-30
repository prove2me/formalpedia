-- Prove2me | Theorems.hex_d9.hex_8e.Thm_FactorialHypergraph_largePrimeFactorSetC_subset
-- name    : FactorialHypergraph.largePrimeFactorSetC_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:22:47.847054+00:00
-- url     : https://prove2.me/theorems/d98ef218-ec2b-4c4a-8552-10df6f81afe0
-- title:
--   Factorial Hypergraph: large Prime Factor Set C subset
-- statement:
--   Raising the threshold constant enlarges the set: a prime factor exceeding
--   `i log i / c` also exceeds `i log i / c'` when `c ≤ c'`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L97-L106
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L97-L106

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.largePrimeFactorSetC_subset {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (N : ℕ) :
    largePrimeFactorSetC c N ⊆ largePrimeFactorSetC c' N := by sorry
