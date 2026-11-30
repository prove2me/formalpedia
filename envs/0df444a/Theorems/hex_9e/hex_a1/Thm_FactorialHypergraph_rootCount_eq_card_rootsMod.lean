-- Prove2me | Theorems.hex_9e.hex_a1.Thm_FactorialHypergraph_rootCount_eq_card_rootsMod
-- name    : FactorialHypergraph.rootCount_eq_card_rootsMod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:17:16.713434+00:00
-- url     : https://prove2.me/theorems/9ea11017-1cb6-5d1f-8d5d-167c54a2eef3
-- title:
--   Factorial Hypergraph: root Count eq card roots Mod
-- statement:
--   `rootCount p` counts the roots of `f` in `ZMod p`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensRoots.lean#L37-L64
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensRoots.lean#L37-L64

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.rootCount_eq_card_rootsMod (p : ℕ) [Fact p.Prime] :
    rootCount p = (rootsMod p).card := by sorry
