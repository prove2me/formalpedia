-- Prove2me | Theorems.hex_6f.hex_cb.Thm_FactorialHypergraph_log_factorial_ge
-- name    : FactorialHypergraph.log_factorial_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:51.273406+00:00
-- url     : https://prove2.me/theorems/6fcbd8fb-b02b-5ba3-a61f-f6bf47f7e8d3
-- title:
--   Factorial Hypergraph: log factorial ge
-- statement:
--   `log (n!) ≥ n log n - n`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L34-L45
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L34-L45

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.log_factorial_ge (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by sorry
