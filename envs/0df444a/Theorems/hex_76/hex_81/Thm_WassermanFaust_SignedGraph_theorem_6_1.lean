-- Prove2me | Theorems.hex_76.hex_81.Thm_WassermanFaust_SignedGraph_theorem_6_1
-- name    : WassermanFaust.SignedGraph.theorem_6_1
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:44.711495+00:00
-- url     : https://prove2.me/theorems/7681d861-27c4-561d-b7eb-ab4f60cefb09
-- title:
--   Theorem 6.1
-- statement:
--   **Theorem 6.1** (Davis 1967), in the book's form with finitely many clusters: a signed graph on a finite node set has a clustering if and only if it contains no cycle with exactly one negative line.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L288-L293

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.theorem_6_1 [Finite V] :
    S.IsClusterableFin ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by sorry
