-- Prove2me | Theorems.hex_b9.hex_0e.Thm_FactorialHypergraph_card_window
-- name    : FactorialHypergraph.card_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:47.048599+00:00
-- url     : https://prove2.me/theorems/b90e7d83-d2d4-52bb-b8ea-7558ca93b783
-- title:
--   Factorial Hypergraph: card window
-- statement:
--   Exactly one element of a window of `d` consecutive integers lies in a given class.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L219-L247
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L219-L247

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_window (u d r : ℕ) (hd : 0 < d) (hr : r < d) :
    ((Finset.Ico u (u + d)).filter (fun t => t % d = r)).card = 1 := by sorry
