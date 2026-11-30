-- Prove2me | Theorems.hex_7d.hex_b1.Thm_FactorialHypergraph_factorial_add_two_sub_factorial
-- name    : FactorialHypergraph.factorial_add_two_sub_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:56.120041+00:00
-- url     : https://prove2.me/theorems/7db18b37-a6cc-5bd3-9e5a-70cff4d73449
-- title:
--   Factorial Hypergraph: factorial add two sub factorial
-- statement:
--   The key identity `(i+2)! - i! = i!·(i² + 3i + 1)` of the manuscript, over `ℕ`
--   (natural subtraction is harmless since `i! ≤ (i+2)!`).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L40-L47
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L40-L47

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.factorial_add_two_sub_factorial (i : ℕ) :
    (i + 2).factorial - i.factorial = i.factorial * fq i := by sorry
