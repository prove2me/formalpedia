-- Prove2me | Theorems.hex_d5.hex_7e.Thm_FactorialHypergraph_card_filter_mod_le
-- name    : FactorialHypergraph.card_filter_mod_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:36:10.243198+00:00
-- url     : https://prove2.me/theorems/d57e93af-39e9-45c3-8f49-00c74398617f
-- title:
--   Factorial Hypergraph: card filter mod le
-- statement:
--   The number of indices `1 ≤ i ≤ N` in a fixed residue class modulo `M`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L310-L328
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L310-L328

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_filter_mod_le (M N r : ℕ) :
    ((Finset.Icc 1 N).filter (fun i => i % M = r)).card ≤ N / M + 1 := by sorry
