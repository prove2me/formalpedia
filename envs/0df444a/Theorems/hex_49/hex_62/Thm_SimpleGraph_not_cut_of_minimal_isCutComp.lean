-- Prove2me | Theorems.hex_49.hex_62.Thm_SimpleGraph_not_cut_of_minimal_isCutComp
-- name    : SimpleGraph.not_cut_of_minimal_isCutComp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:10.839495+00:00
-- url     : https://prove2.me/theorems/49623f92-974c-5f7d-a2b2-d9cf0152ebbb
-- title:
--   No cut vertex inside a minimal cut component
-- statement:
--   In a connected graph, a vertex of a minimal cut component is not a cut vertex.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L949-L996

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.not_cut_of_minimal_isCutComp [Finite V] {H : SimpleGraph V}
    (hHconn : H.Connected) {R : Finset V} {c : V} {S : Finset V}
    (hS : IsCutComp H c S) (hSR : S ⊆ R)
    (hmin : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S ≤ #S')
    {x : V} (hxS : x ∈ S) : (H.induce ({x}ᶜ : Set V)).Connected := by sorry
