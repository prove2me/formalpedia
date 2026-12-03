-- Prove2me | Theorems.hex_ca.hex_6c.Thm_DiestelGraphTheory_plane_path_realization
-- name    : DiestelGraphTheory.plane_path_realization
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T22:58:44.207154+00:00
-- url     : https://prove2.me/theorems/ca6c8014-938d-54cf-89db-c60d2fe8bcc7
-- title:
--   An abstract path is realized by a simple arc in a plane graph
-- statement:
--   A simple abstract path between distinct vertices in a plane graph is drawn by an injective continuous path, whose image is the union of its geometric edges and meets the graph’s vertex set only at vertices of the abstract path.
-- source:
--   R. Diestel, Graph Theory, 6th ed., Springer GTM 173 (2025), https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch4.pdf. Section 4.2, passage between the abstract graph and the drawing. The path realization provides the embedded cycle used in the proof of Theorem 4.2.9.

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem plane_path_realization (G : PlaneGraph) {x y : G.V}
    (p : G.toSimpleGraph.Walk x y) (hp : p.IsPath) (hne : x ≠ y) :
    ∃ (A : Set (Set (ℝ × ℝ))) (γ : Path x.val y.val), A ⊆ G.E ∧
      Function.Injective γ ∧ Set.range γ = ⋃₀ A ∧
      (∀ z ∈ G.V, z ∈ ⋃₀ A → ∃ v ∈ p.support, v.val = z) := by sorry

end DiestelGraphTheory
