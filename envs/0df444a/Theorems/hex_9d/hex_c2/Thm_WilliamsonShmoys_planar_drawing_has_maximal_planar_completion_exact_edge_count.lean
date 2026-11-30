-- Prove2me | Theorems.hex_9d.hex_c2.Thm_WilliamsonShmoys_planar_drawing_has_maximal_planar_completion_exact_edge_count
-- name    : WilliamsonShmoys.planar_drawing_has_maximal_planar_completion_exact_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T01:46:23.4506+00:00
-- url     : https://prove2.me/theorems/9dc2d56c-7713-4073-bcb9-34843c939a07
-- title:
--   Maximal drawable completion for exact edge count
-- statement:
--   Every drawable graph on a finite ordered vertex type has a drawable supergraph on the same vertices that has no proper drawable supergraph.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_has_maximal_planar_completion_exact_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N) :
    ∃ L : SimpleGraph V,
      N ≤ L ∧ WilliamsonShmoys.HasPlanarDrawingOn L ∧
      ∀ M : SimpleGraph V, L ≤ M →
        WilliamsonShmoys.HasPlanarDrawingOn M → M = L := by sorry
