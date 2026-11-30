-- Prove2me | Theorems.hex_6e.hex_f4.Thm_FactorialHypergraph_filter_prime_Ioc
-- name    : FactorialHypergraph.filter_prime_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:57.617856+00:00
-- url     : https://prove2.me/theorems/6ef42cb8-e9ea-5722-aa35-1e9363bac633
-- title:
--   Factorial Hypergraph: filter prime Ioc
-- statement:
--   The Factorial Hypergraph construction uses the filter prime Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L286-L291
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L286-L291

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.filter_prime_Ioc (n : ℕ) : (Finset.Ioc 1 n).filter Nat.Prime = primesLE n := by sorry
