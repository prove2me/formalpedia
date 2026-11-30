-- Prove2me | Theorems.hex_9f.hex_34.Thm_FactorialHypergraph_sum_inv_sqrt_le
-- name    : FactorialHypergraph.sum_inv_sqrt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:20.256688+00:00
-- url     : https://prove2.me/theorems/9f34e44f-4ff0-5437-b0c2-ee9f1265fdd8
-- title:
--   Factorial Hypergraph: sum inv sqrt le
-- statement:
--   `∑_{b ≤ B} 1/√b ≤ 2 √B`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L392-L408
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L392-L408

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_inv_sqrt_le (B : ℕ) :
    ∑ b ∈ Finset.Icc 1 B, 1 / Real.sqrt b ≤ 2 * Real.sqrt B := by sorry
