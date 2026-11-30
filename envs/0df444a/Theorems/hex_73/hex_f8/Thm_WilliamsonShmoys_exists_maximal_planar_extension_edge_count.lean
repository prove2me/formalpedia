-- Prove2me | Theorems.hex_73.hex_f8.Thm_WilliamsonShmoys_exists_maximal_planar_extension_edge_count
-- name    : WilliamsonShmoys.exists_maximal_planar_extension_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T00:04:14.110085+00:00
-- url     : https://prove2.me/theorems/73f867b6-e5ee-4cd9-95c2-56271e131160
-- title:
--   Triangulated planar extension on the same vertices
-- statement:
--   Every finite simple graph with at least three vertices and a drawing of the specified kind is a subgraph, on the same vertex set, of a graph with such a drawing and exactly 3|V|−6 edges. This includes three vertices, where the extension is the triangle.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_planar_extension_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      K.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
