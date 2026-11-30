-- Prove2me | Theorems.hex_52.hex_05.Thm_FactorialHypergraph_card_Tset_le
-- name    : FactorialHypergraph.card_Tset_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:42:28.382418+00:00
-- url     : https://prove2.me/theorems/52058775-1d5a-5b02-b0cb-0ac7e63ae3ec
-- title:
--   Factorial Hypergraph: card Tset le
-- statement:
--   `H ≤ L/m + 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L157-L181
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L157-L181

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_Tset_le (L m a : ℕ) (hm : 0 < m) :
    ((Tset L m a).card : ℝ) ≤ (L : ℝ) / (m : ℝ) + 1 := by sorry
