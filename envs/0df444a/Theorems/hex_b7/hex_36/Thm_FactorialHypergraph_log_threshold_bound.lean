-- Prove2me | Theorems.hex_b7.hex_36.Thm_FactorialHypergraph_log_threshold_bound
-- name    : FactorialHypergraph.log_threshold_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:41.646622+00:00
-- url     : https://prove2.me/theorems/b736ccb7-0126-5314-9a83-de611cfc4377
-- title:
--   Factorial Hypergraph: log threshold bound
-- statement:
--   The elementary threshold inequality used in the weight bookkeeping of Proposition 5.1:
--   once `t ≥ (1840/a)²` one has `log 2 + log 21 + log t ≤ (a/80) t`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L87-L111
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L87-L111

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.log_threshold_bound {a t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : (1840 / a) ^ 2 ≤ t) :
    Real.log 2 + Real.log 21 + Real.log t ≤ a / 80 * t := by sorry
