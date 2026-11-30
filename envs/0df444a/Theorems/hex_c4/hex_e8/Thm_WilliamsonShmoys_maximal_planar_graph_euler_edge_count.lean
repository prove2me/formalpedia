-- Prove2me | Theorems.hex_c4.hex_e8.Thm_WilliamsonShmoys_maximal_planar_graph_euler_edge_count
-- name    : WilliamsonShmoys.maximal_planar_graph_euler_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T04:13:02.140828+00:00
-- url     : https://prove2.me/theorems/c4e8fd08-2151-4101-b2e6-fe6634139650
-- title:
--   An edge-maximal planar graph has the Euler edge count
-- statement:
--   A finite simple graph with at least three vertices that is maximal among planar supergraphs on its vertex set has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

theorem WilliamsonShmoys.maximal_planar_graph_euler_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V,
      K.edgeSet ⊆ L.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn L →
      L.edgeSet ⊆ K.edgeSet) :
    K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
