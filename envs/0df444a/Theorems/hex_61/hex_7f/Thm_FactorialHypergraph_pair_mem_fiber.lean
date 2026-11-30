-- Prove2me | Theorems.hex_61.hex_7f.Thm_FactorialHypergraph_pair_mem_fiber
-- name    : FactorialHypergraph.pair_mem_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:03.05346+00:00
-- url     : https://prove2.me/theorems/617f99dc-d997-5b78-83dc-13ceecc7baf4
-- title:
--   Factorial Hypergraph: pair mem fiber
-- statement:
--   Consequently, both `i` and `i+2` lie in the fibre `E_{q, i!}` whenever
--   `q ∣ f(i)` and `2 ≤ i`, `i + 2 ≤ L`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L111-L115
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L111-L115

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.pair_mem_fiber {L i q : ℕ} (h : q ∣ fq i) (hi : 2 ≤ i) (hiL : i + 2 ≤ L) :
    i ∈ fiber L q i.factorial ∧ (i + 2) ∈ fiber L q i.factorial := by sorry
