-- Prove2me | Theorems.hex_94.hex_07.Thm_FactorialHypergraph_coprime_of_mem_sieveDivisors
-- name    : FactorialHypergraph.coprime_of_mem_sieveDivisors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:15:16.96149+00:00
-- url     : https://prove2.me/theorems/94072d3c-3b27-59b4-83ef-bd370cdf7b2d
-- title:
--   Factorial Hypergraph: coprime of mem sieve Divisors
-- statement:
--   Every divisor of `∏ P` is coprime to `m`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L100-L113
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L100-L113

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.coprime_of_mem_sieveDivisors {m d : ℕ} {z : ℝ}
    (hd : d ∈ sieveDivisors (sievePrimes m z)) : Nat.Coprime d m ∧ 0 < d := by sorry
