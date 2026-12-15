-- Prove2me | Theorems.hex_78.hex_9c.Thm_WassermanFaust_SignedGraph_cluster_of_negCount
-- name    : WassermanFaust.SignedGraph.cluster_of_negCount
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:31.888637+00:00
-- url     : https://prove2.me/theorems/789c99b1-4023-560d-8589-b46c970b4a3b
-- title:
--   In a clusterable signed graph, a walk with no negative line stays inside one cluster, and a walk with exactly one negative line ends in a different cl
-- statement:
--   In a clusterable signed graph, a walk with no negative line stays inside one cluster, and a walk with exactly one negative line ends in a different cluster from where it started.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L206-L224

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.cluster_of_negCount {r : Setoid V}
    (hr : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p = 0 → r u v) ∧ (S.negCount p = 1 → ¬ r u v) := by sorry
