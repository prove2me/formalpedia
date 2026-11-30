-- Prove2me | Theorems.hex_93.hex_a3.Thm_WilliamsonShmoys_edge_bound_of_edgeMaximal_planar
-- name    : WilliamsonShmoys.edge_bound_of_edgeMaximal_planar
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T12:07:23.759705+00:00
-- url     : https://prove2.me/theorems/93a36477-a46b-4b11-b4cb-7379952edbbc
-- title:
--   Edge bound for an inclusion-maximal drawable graph
-- statement:
--   A drawable graph on at least three finite ordered vertices that has no proper drawable supergraph has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.edge_bound_of_edgeMaximal_planar
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hMax : ∀ M : SimpleGraph V,
      L ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = L) :
    3 * Fintype.card V ≤ L.edgeSet.ncard + 6 := by sorry
