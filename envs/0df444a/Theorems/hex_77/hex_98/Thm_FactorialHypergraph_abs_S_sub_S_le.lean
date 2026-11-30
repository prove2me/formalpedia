-- Prove2me | Theorems.hex_77.hex_98.Thm_FactorialHypergraph_abs_S_sub_S_le
-- name    : FactorialHypergraph.abs_S_sub_S_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:53:08.134156+00:00
-- url     : https://prove2.me/theorems/7798650f-274f-4730-91f3-21a9d624a0be
-- title:
--   Factorial Hypergraph: abs S sub S le
-- statement:
--   Tail estimate for `S`, by the Dirichlet test.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L116-L135
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L116-L135

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_S_sub_S_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |S N - S M| ≤ 2 / (M + 1) := by sorry
