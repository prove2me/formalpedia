-- Prove2me | Theorems.hex_b9.hex_73.Thm_FactorialHypergraph_card_le_card_rootsMod
-- name    : FactorialHypergraph.card_le_card_rootsMod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:03.460046+00:00
-- url     : https://prove2.me/theorems/b973305e-3a4b-5645-b0c3-75227a3d00a3
-- title:
--   Factorial Hypergraph: card le card roots Mod
-- statement:
--   A set of pairwise incongruent (modulo `pᵃ`) roots of `f` modulo `pᵃ` injects into the
--   set of roots of `f` modulo `p`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L289-L307
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L289-L307

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_le_card_rootsMod {p a : ℕ} [Fact p.Prime] (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (s : Finset ℕ) (hincong : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD p ^ a] → i = j)
    (hdvd : ∀ i ∈ s, p ^ a ∣ fq i) : s.card ≤ (rootsMod p).card := by sorry
