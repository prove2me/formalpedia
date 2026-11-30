-- Prove2me | Theorems.hex_74.hex_dd.Thm_WilliamsonShmoys_finite_planar_supergraph_maximal_extension
-- name    : WilliamsonShmoys.finite_planar_supergraph_maximal_extension
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T13:18:25.960074+00:00
-- url     : https://prove2.me/theorems/74ddc353-171c-4def-944f-c7dfeb52113f
-- title:
--   A finite planar supergraph extension can be chosen maximal
-- statement:
--   Every graph with the specified planar drawing has a supergraph on the same finite vertex type that admits a planar drawing and is maximal among such supergraphs under edge inclusion.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.finite_planar_supergraph_maximal_extension
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
        ∀ L : SimpleGraph V, K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L = K := by sorry
