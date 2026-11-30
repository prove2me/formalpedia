-- Prove2me | Theorems.hex_59.hex_6a.Thm_FactorialHypergraph_one_add_le_one_div
-- name    : FactorialHypergraph.one_add_le_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:56.930388+00:00
-- url     : https://prove2.me/theorems/596aaf38-9bfe-56d8-8cba-ef033c09c544
-- title:
--   Factorial Hypergraph: one add le one div
-- statement:
--   The Factorial Hypergraph construction uses the one add le one div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L91-L93
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L91-L93

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.one_add_le_one_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 + r ≤ 1 / (1 - r) := by sorry
