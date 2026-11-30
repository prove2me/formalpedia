-- Prove2me | Theorems.hex_a8.hex_1a.Thm_FactorialHypergraph_sum_cPrime_invLog
-- name    : FactorialHypergraph.sum_cPrime_invLog
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:09.68833+00:00
-- url     : https://prove2.me/theorems/a81a6cda-581b-585f-9722-95145d8fef2a
-- title:
--   Factorial Hypergraph: sum c Prime inv Log
-- statement:
--   The Factorial Hypergraph construction uses the sum c Prime inv Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L321-L335
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L321-L335

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_cPrime_invLog (N : ℕ) :
    ∑ n ∈ Finset.Ioc 1 N, cPrime n * invLog n = ∑ p ∈ primesLE N, (1 : ℝ) / p := by sorry
