-- Prove2me | Theorems.hex_7a.hex_1e.Thm_FactorialHypergraph_sum_cPrime
-- name    : FactorialHypergraph.sum_cPrime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:58.341895+00:00
-- url     : https://prove2.me/theorems/7a1eed3d-2aec-4ab2-b440-a5ed1fc37b7e
-- title:
--   Factorial Hypergraph: sum c Prime
-- statement:
--   The Factorial Hypergraph construction uses the sum c Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L293-L296
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L293-L296

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.sum_cPrime (n : ℕ) : ∑ k ∈ Finset.Ioc 1 n, cPrime k = primeLogSum n := by sorry
