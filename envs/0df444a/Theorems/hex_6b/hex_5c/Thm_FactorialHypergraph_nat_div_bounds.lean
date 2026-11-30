-- Prove2me | Theorems.hex_6b.hex_5c.Thm_FactorialHypergraph_nat_div_bounds
-- name    : FactorialHypergraph.nat_div_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:50.26322+00:00
-- url     : https://prove2.me/theorems/6b5cbf30-6244-5437-9d58-f44c4e603856
-- title:
--   Factorial Hypergraph: nat div bounds
-- statement:
--   Elementary bounds for the natural-number quotient.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L145-L154
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L145-L154

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.nat_div_bounds (x m : ℕ) (hm : 0 < m) :
    ((x / m : ℕ) : ℝ) ≤ (x : ℝ) / (m : ℝ) ∧ (x : ℝ) / (m : ℝ) < ((x / m : ℕ) : ℝ) + 1 := by sorry
