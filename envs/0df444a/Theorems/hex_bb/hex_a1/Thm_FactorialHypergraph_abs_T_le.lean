-- Prove2me | Theorems.hex_bb.hex_a1.Thm_FactorialHypergraph_abs_T_le
-- name    : FactorialHypergraph.abs_T_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:39.403181+00:00
-- url     : https://prove2.me/theorems/bba1de08-13a3-5d9e-b62a-556d91ad860c
-- title:
--   Factorial Hypergraph: abs T le
-- statement:
--   `T` is bounded.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L138-L171
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L138-L171

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_T_le (N : ℕ) : |T N| ≤ 2 := by sorry
