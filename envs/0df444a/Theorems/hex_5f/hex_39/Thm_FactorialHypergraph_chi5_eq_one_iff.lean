-- Prove2me | Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
-- name    : FactorialHypergraph.chi5_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:13:28.168709+00:00
-- url     : https://prove2.me/theorems/5f39fb00-f68f-5083-adc2-675ac8619352
-- title:
--   Factorial Hypergraph: chi5 eq one iff
-- statement:
--   The primes counted by `χ₅ = 1` are exactly those in the two residue classes `±1 (mod 5)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Mertens.lean#L49-L52
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Mertens.lean#L49-L52

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.chi5_eq_one_iff (n : ℕ) : chi5 n = 1 ↔ (n % 5 = 1 ∨ n % 5 = 4) := by sorry
