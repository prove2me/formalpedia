-- Prove2me | Theorems.hex_4f.hex_34.Thm_FactorialHypergraph_collision_criterion
-- name    : FactorialHypergraph.collision_criterion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:13.029322+00:00
-- url     : https://prove2.me/theorems/4f348ee2-e06a-4d34-a61f-b3926c91ba2d
-- title:
--   Factorial Hypergraph: collision criterion
-- statement:
--   **Collision criterion** (Proposition 2.4).  For `2 ≤ i ≤ j ≤ L` and a prime `q > L`,
--   the factorials `i!` and `j!` collide modulo `q` exactly when the ascending product
--   `∏_{r=i+1}^{j} r` is `1` modulo `q`, equivalently when `q` divides that product minus one.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L62-L98
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CollisionCriterion.lean#L62-L98

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.collision_criterion {L i j q : ℕ} (hq : q.Prime) (hqL : L < q)
    (hij : i ≤ j) (hjL : j ≤ L) :
    (i.factorial ≡ j.factorial [MOD q] ↔ (∏ r ∈ Finset.Ioc i j, r) ≡ 1 [MOD q]) ∧
    ((∏ r ∈ Finset.Ioc i j, r) ≡ 1 [MOD q] ↔
      (q : ℤ) ∣ ((∏ r ∈ Finset.Ioc i j, r : ℕ) : ℤ) - 1) := by sorry
