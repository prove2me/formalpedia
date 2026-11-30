-- Prove2me | Theorems.hex_9a.hex_14.Thm_WilliamsonShmoys_maximal_planar_drawing_connected
-- name    : WilliamsonShmoys.maximal_planar_drawing_connected
-- status  : Disproved
-- author  : @Eyal1990
-- created : 2026-10-26T03:06:03.575966+00:00
-- url     : https://prove2.me/theorems/9a14afbb-706f-485c-bdcb-0206e211fde2
-- title:
--   A maximal drawable graph is connected
-- statement:
--   An inclusion-maximal graph with such a planar drawing is connected. If it had distinct components, an arc could be routed through the complement of the finite drawing to add an edge between them while preserving planarity.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_drawing_connected
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V,
      H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = H) :
    H.Connected := by sorry
