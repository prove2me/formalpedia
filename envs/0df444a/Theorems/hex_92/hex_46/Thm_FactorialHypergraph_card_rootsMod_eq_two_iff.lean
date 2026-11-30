-- Prove2me | Theorems.hex_92.hex_46.Thm_FactorialHypergraph_card_rootsMod_eq_two_iff
-- name    : FactorialHypergraph.card_rootsMod_eq_two_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:18.724059+00:00
-- url     : https://prove2.me/theorems/9246e5fe-2593-5f6d-95b0-feb14038d294
-- title:
--   Factorial Hypergraph: card roots Mod eq two iff
-- statement:
--   `ρ(p) = 2` exactly for the primes `p ≡ ±1 (mod 5)`; for the remaining primes
--   `p ≠ 2, 5` one has `ρ(p) = 0`, so `ρ(p) ∈ {0, 2}`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L224-L251
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L224-L251

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_rootsMod_eq_two_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 2 ↔ (p % 5 = 1 ∨ p % 5 = 4) := by sorry
