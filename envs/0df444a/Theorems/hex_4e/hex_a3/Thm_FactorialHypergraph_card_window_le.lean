-- Prove2me | Theorems.hex_4e.hex_a3.Thm_FactorialHypergraph_card_window_le
-- name    : FactorialHypergraph.card_window_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:43:09.601376+00:00
-- url     : https://prove2.me/theorems/4ea3ad27-43de-5806-82ed-20eca7622330
-- title:
--   Factorial Hypergraph: card window le
-- statement:
--   At most one element of a window of length `≤ d` lies in a given class.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L250-L259
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L250-L259

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_window_le (u s d r : ℕ) (hs : s ≤ d) :
    ((Finset.Ico u (u + s)).filter (fun t => t % d = r)).card ≤ 1 := by sorry
