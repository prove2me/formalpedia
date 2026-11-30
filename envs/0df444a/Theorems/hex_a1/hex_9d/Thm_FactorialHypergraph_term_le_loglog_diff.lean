-- Prove2me | Theorems.hex_a1.hex_9d.Thm_FactorialHypergraph_term_le_loglog_diff
-- name    : FactorialHypergraph.term_le_loglog_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:47.88116+00:00
-- url     : https://prove2.me/theorems/a19dbd4c-50ee-5da8-bcf7-431456ba28fe
-- title:
--   Factorial Hypergraph: term le loglog diff
-- statement:
--   The successive differences of `log log` are bounded below by the summation-by-parts
--   terms.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L393-L406
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L393-L406

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.term_le_loglog_diff {n : ℕ} (hn : 2 ≤ n) :
    Real.log n * (invLog n - invLog (n + 1))
      ≤ Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n) := by sorry
