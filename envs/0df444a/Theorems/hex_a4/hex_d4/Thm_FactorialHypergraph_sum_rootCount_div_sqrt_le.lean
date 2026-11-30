-- Prove2me | Theorems.hex_a4.hex_d4.Thm_FactorialHypergraph_sum_rootCount_div_sqrt_le
-- name    : FactorialHypergraph.sum_rootCount_div_sqrt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:51.964182+00:00
-- url     : https://prove2.me/theorems/a4d4be57-b0f2-5930-b405-c1067089ed55
-- title:
--   Factorial Hypergraph: sum root Count div sqrt le
-- statement:
--   **Unconditional.**  `∑_{m ≤ N} R(m)/√m ≤ 2 √N (1 + log N)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L419-L475
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L419-L475

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_rootCount_div_sqrt_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (rootCount m : ℝ) / Real.sqrt m
      ≤ 2 * Real.sqrt N * (1 + Real.log N) := by sorry
