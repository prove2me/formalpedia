-- Prove2me | Theorems.hex_a7.hex_fe.Thm_FactorialHypergraph_MertensSecond_sum_vonMangoldt_div_ge
-- name    : FactorialHypergraph.MertensSecond.sum_vonMangoldt_div_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:47.910171+00:00
-- url     : https://prove2.me/theorems/a7fe8d13-5a44-4cd8-bb5b-8b331e4ef582
-- title:
--   Mertens Second: sum von Mangoldt div ge
-- statement:
--   **Mertens' first theorem, lower bound.**  `∑_{n ≤ N} Λ(n)/n ≥ log N - 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L54-L77
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L54-L77

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.MertensSecond.sum_vonMangoldt_div_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Finset.Icc 1 N, vonMangoldt n / n := by sorry

alias «FactorialHypergraph».«sum_vonMangoldt_div_ge» := FactorialHypergraph.MertensSecond.sum_vonMangoldt_div_ge
