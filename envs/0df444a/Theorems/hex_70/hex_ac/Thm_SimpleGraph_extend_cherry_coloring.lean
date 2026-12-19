-- Prove2me | Theorems.hex_70.hex_ac.Thm_SimpleGraph_extend_cherry_coloring
-- name    : SimpleGraph.extend_cherry_coloring
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:01.591731+00:00
-- url     : https://prove2.me/theorems/70ac590b-da30-5f4c-a8ab-646372ea304e
-- title:
--   Extending a colouring from a cherry
-- statement:
--   Lovász's step: if $x, y$ are neighbours of $r$ and a $k$-colouring of an induced subgraph gives $x$ and $y$ the same colour, it extends greedily along a list in which every vertex other than $r$ has a later neighbour, so $G$ is $k$-colourable (maximum degree at most $k$).
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L743-L825

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.extend_cherry_coloring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ k) {r x y : V} (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) :
    ∀ (M : List V) (S : Finset V), M.Nodup → HasLaterNeighbor G r M →
      (∀ v : V, v ∈ M ↔ v ∉ S) → ∀ (hxS : x ∈ S) (hyS : y ∈ S),
      (∃ C : (G.induce (S : Set V)).Coloring (Fin k), C ⟨x, hxS⟩ = C ⟨y, hyS⟩) →
      G.Colorable k := by sorry
