-- Prove2me | Theorems.hex_57.hex_e0.Thm_WassermanFaust_SignedGraph_theorem_6_2
-- name    : WassermanFaust.SignedGraph.theorem_6_2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:45.170216+00:00
-- url     : https://prove2.me/theorems/57e029d0-3d1a-501c-b3eb-c81c0a979c9f
-- title:
--   Theorem 6.2
-- statement:
--   **Theorem 6.2** (Davis 1967). For a complete signed graph the following four statements are equivalent: 1. the graph is clusterable; 2. the graph has a unique clustering; 3. the graph has no cycle (of any length) with exactly one negative line; 4. the graph has no cycle of length 3 with exactly one negative line.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L325-L371

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.theorem_6_2 (hS : S.graph = ⊤) :
    List.TFAE [S.IsClusterable, ∃! r : Setoid V, S.IsClustering r,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 → S.negCount c ≠ 1] := by sorry
