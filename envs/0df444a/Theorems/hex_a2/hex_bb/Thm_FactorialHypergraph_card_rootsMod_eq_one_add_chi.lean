-- Prove2me | Theorems.hex_a2.hex_bb.Thm_FactorialHypergraph_card_rootsMod_eq_one_add_chi
-- name    : FactorialHypergraph.card_rootsMod_eq_one_add_chi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:45:54.5566+00:00
-- url     : https://prove2.me/theorems/a2bbe2c1-68a4-5042-9eeb-c50c8d4ad940
-- title:
--   Factorial Hypergraph: card roots Mod eq one add chi
-- statement:
--   **Equation (3.5)**: `ρ(p) = 1 + χ₅(p)` for every odd prime `p`, where
--   `χ₅(p) = (p/5)` is the quadratic residue character modulo `5`; it equals `(5/p)` by
--   quadratic reciprocity, since `5 ≡ 1 (mod 4)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L214-L220
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L214-L220

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_rootsMod_eq_one_add_chi (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((rootsMod p).card : ℤ) = 1 + legendreSym 5 p := by sorry
