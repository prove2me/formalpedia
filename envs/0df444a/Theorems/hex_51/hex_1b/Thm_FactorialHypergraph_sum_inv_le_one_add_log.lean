-- Prove2me | Theorems.hex_51.hex_1b.Thm_FactorialHypergraph_sum_inv_le_one_add_log
-- name    : FactorialHypergraph.sum_inv_le_one_add_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:27.558597+00:00
-- url     : https://prove2.me/theorems/511bfa36-bf0d-5280-b8ac-ffeaa262f9d1
-- title:
--   Factorial Hypergraph: sum inv le one add log
-- statement:
--   `∑_{a ≤ N} 1/a ≤ 1 + log N`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L411-L416
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L411-L416

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_inv_le_one_add_log (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a ≤ 1 + Real.log N := by sorry
