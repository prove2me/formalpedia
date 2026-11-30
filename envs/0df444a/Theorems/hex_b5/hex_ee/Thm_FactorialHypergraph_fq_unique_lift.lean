-- Prove2me | Theorems.hex_b5.hex_ee.Thm_FactorialHypergraph_fq_unique_lift
-- name    : FactorialHypergraph.fq_unique_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:40.695536+00:00
-- url     : https://prove2.me/theorems/b5eeee11-d379-57f0-8222-93be66c3caa2
-- title:
--   Factorial Hypergraph: fq unique lift
-- statement:
--   **The Hensel step.**  A root of `f` modulo a prime `p ≠ 5` has at most one lift to a
--   root modulo `pᵃ`: if `pᵃ` divides both `f(i)` and `f(j)` and `i ≡ j (mod p)`, then already
--   `i ≡ j (mod pᵃ)`.  Together with `card_rootsMod_eq_one_add_chi` this is the statement
--   that `f` has exactly `ρ(p)` root classes modulo every power `pᵃ`, `p ≠ 2, 5`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L152-L156
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L152-L156

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.fq_unique_lift {p a i j : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (hi : p ^ a ∣ fq i) (hj : p ^ a ∣ fq j) (hij : i ≡ j [MOD p]) : i ≡ j [MOD p ^ a] := by sorry
