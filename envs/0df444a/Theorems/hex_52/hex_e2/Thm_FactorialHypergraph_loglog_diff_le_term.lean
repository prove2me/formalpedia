-- Prove2me | Theorems.hex_52.hex_e2.Thm_FactorialHypergraph_loglog_diff_le_term
-- name    : FactorialHypergraph.loglog_diff_le_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:56.547332+00:00
-- url     : https://prove2.me/theorems/52e23c93-2efb-506c-ac67-5ed45d472e77
-- title:
--   Factorial Hypergraph: loglog diff le term
-- statement:
--   ... and above, with an error which is summable.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L409-L454
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L409-L454

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.loglog_diff_le_term {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)
      ≤ Real.log n * (invLog n - invLog (n + 1))
        + (1 / (n : ℝ) ^ 2) / (Real.log 2) ^ 2 := by sorry
