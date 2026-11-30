-- Prove2me | Theorems.hex_8c.hex_c2.Thm_FactorialHypergraph_log_sub_log_bounds
-- name    : FactorialHypergraph.log_sub_log_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:59:22.967197+00:00
-- url     : https://prove2.me/theorems/8cc21b59-8e25-462e-9c20-7caeaee7d999
-- title:
--   Factorial Hypergraph: log sub log bounds
-- statement:
--   The elementary two-sided comparison `(b-a)/b ≤ log b - log a ≤ (b-a)/a`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L376-L389
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L376-L389

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.log_sub_log_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by sorry
