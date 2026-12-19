-- Prove2me | Theorems.hex_95.hex_26.Thm_SimpleGraph_connected_compl_pair_of_cutComp
-- name    : SimpleGraph.connected_compl_pair_of_cutComp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:07.644781+00:00
-- url     : https://prove2.me/theorems/95264851-1bb3-533a-9c5d-590dddb54623
-- title:
--   Removing two vertices from different blocks keeps G connected
-- statement:
--   With $u$ of degree $k \ge 3$, vertices $x, y$ of $G - u$ on different sides of a cut component, neither a cut vertex of $G - u$, the graph $G - \{x,y\}$ is connected.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L1088-L1163

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.connected_compl_pair_of_cutComp [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {u : V} (hdeg_u : G.degree u = k)
    {c₁ x y : ({u}ᶜ : Set V)} {S₁ : Finset ({u}ᶜ : Set V)}
    (hS₁ : IsCutComp (G.induce ({u}ᶜ : Set V)) c₁ S₁)
    (hxS₁ : x ∈ S₁) (hyc₁ : y ≠ c₁) (hyS₁ : y ∉ S₁)
    (hHx : ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Connected)
    (hHy : ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Connected) :
    (G.induce ({x.1, y.1}ᶜ : Set V)).Connected := by sorry
