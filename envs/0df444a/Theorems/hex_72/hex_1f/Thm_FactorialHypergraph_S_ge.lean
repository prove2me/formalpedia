-- Prove2me | Theorems.hex_72.hex_1f.Thm_FactorialHypergraph_S_ge
-- name    : FactorialHypergraph.S_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:06:33.386996+00:00
-- url     : https://prove2.me/theorems/721f6cfd-14fc-4389-9866-a230e02fdd1a
-- title:
--   Factorial Hypergraph: S ge
-- statement:
--   **Explicit positivity of `L(1, χ₅)` at the level of partial sums.**
--   For `N ≥ 5` one has `S N ≥ 1/12`; here `S 5 = 5/12` and the tail is at most `1/3`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L175-L181
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L175-L181

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.S_ge {N : ℕ} (hN : 5 ≤ N) : (1 : ℝ) / 12 ≤ S N := by sorry
