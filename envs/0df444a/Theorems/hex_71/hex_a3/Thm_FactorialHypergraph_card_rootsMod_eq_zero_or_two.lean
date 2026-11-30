-- Prove2me | Theorems.hex_71.hex_a3.Thm_FactorialHypergraph_card_rootsMod_eq_zero_or_two
-- name    : FactorialHypergraph.card_rootsMod_eq_zero_or_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:57.078831+00:00
-- url     : https://prove2.me/theorems/71a3a0b6-fd7b-55a6-9dc9-33af712cd7d7
-- title:
--   Factorial Hypergraph: card roots Mod eq zero or two
-- statement:
--   `ρ(p) ∈ {0, 2}` for every prime `p ≠ 2, 5`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L254-L274
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L254-L274

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_rootsMod_eq_zero_or_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 0 ∨ (rootsMod p).card = 2 := by sorry
