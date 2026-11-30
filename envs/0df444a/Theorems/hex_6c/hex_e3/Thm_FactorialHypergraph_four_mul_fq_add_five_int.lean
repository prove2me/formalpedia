-- Prove2me | Theorems.hex_6c.hex_e3.Thm_FactorialHypergraph_four_mul_fq_add_five_int
-- name    : FactorialHypergraph.four_mul_fq_add_five_int
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:36.655134+00:00
-- url     : https://prove2.me/theorems/6ce3f991-c43a-5be9-83e0-0068a9b8c618
-- title:
--   Factorial Hypergraph: four mul fq add five int
-- statement:
--   **Equation (3.4)** over `ℤ`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L43-L44
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L43-L44

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.four_mul_fq_add_five_int (t : ℤ) : 4 * (t ^ 2 + 3 * t + 1) + 5 = (2 * t + 3) ^ 2 := by sorry
