-- Prove2me | Theorems.hex_5d.hex_2d.Thm_WassermanFaust_SignedGraph_cast_negCount_of_bipartition
-- name    : WassermanFaust.SignedGraph.cast_negCount_of_bipartition
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:31.219007+00:00
-- url     : https://prove2.me/theorems/5d2d0fe8-51a6-5d85-a960-a7679d86663d
-- title:
--   Along any walk, the parity of the number of negative lines is the change of side, when positive lines stay inside A or its complement and negative lin
-- statement:
--   Along any walk, the parity of the number of negative lines is the change of side, when positive lines stay inside `A` or its complement and negative lines cross.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean#L158-L170

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.cast_negCount_of_bipartition {A : Set V} [DecidablePred (· ∈ A)]
    (hA : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ (u ∈ A ↔ v ∉ A)))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p : ZMod 2) = (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) := by sorry
