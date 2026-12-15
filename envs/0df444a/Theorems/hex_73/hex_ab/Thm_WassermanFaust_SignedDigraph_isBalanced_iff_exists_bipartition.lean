-- Prove2me | Theorems.hex_73.hex_ab.Thm_WassermanFaust_SignedDigraph_isBalanced_iff_exists_bipartition
-- name    : WassermanFaust.SignedDigraph.isBalanced_iff_exists_bipartition
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:44.760008+00:00
-- url     : https://prove2.me/theorems/73ab8173-639b-5754-8bf5-bc0937c843f6
-- title:
--   The structure theorem for signed digraphs
-- statement:
--   **The structure theorem for signed digraphs** (Cartwright and Harary). If reciprocated arcs carry the same sign, a signed digraph is balanced if and only if its nodes split into two subsets with every positive arc inside a subset and every negative arc between the subsets.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L463-L480

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedDigraph
variable {V : Type*} (D : SignedDigraph V)
variable {D}

theorem WassermanFaust.SignedDigraph.isBalanced_iff_exists_bipartition (hD : D.SignsAgree) :
    D.IsBalanced ↔ ∃ A : Set V,
      ∀ u v, u ≠ v → D.arc u v → (D.negative u v = true ↔ (u ∈ A ↔ v ∉ A)) := by sorry
