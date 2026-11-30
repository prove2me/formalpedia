-- Prove2me | Theorems.hex_ac.hex_09.Thm_FactorialHypergraph_sum_cChi
-- name    : FactorialHypergraph.sum_cChi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:46.543051+00:00
-- url     : https://prove2.me/theorems/ac098d14-02db-4b2a-a79c-bfd10af38ec4
-- title:
--   Factorial Hypergraph: sum c Chi
-- statement:
--   The Factorial Hypergraph construction uses the sum c Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L298-L301
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L298-L301

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_cChi (n : ℕ) : ∑ k ∈ Finset.Ioc 1 n, cChi k = primeChiLogSum n := by sorry
