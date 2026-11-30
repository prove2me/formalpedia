-- Prove2me | Theorems.hex_c2.hex_03.Thm_WilliamsonShmoys_planar_maximal_extension_v2
-- name    : WilliamsonShmoys.planar_maximal_extension_v2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T02:32:36.421309+00:00
-- url     : https://prove2.me/theorems/c2030862-89d6-4513-8a87-4150d0183a5b
-- title:
--   Maximal drawable supergraph extension
-- statement:
--   Every drawable graph on a finite linearly ordered vertex type has a drawable supergraph on the same type that is maximal among drawable supergraphs. The statement has no lower bound on the number of vertices, so it also covers empty and small vertex types. Its proof route is to range over the finite collection of simple graphs on V containing H and satisfying the drawing predicate, which is nonempty because it contains H, and select one with greatest edge count. Any drawable supergraph must then have the same edge set.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.planar_maximal_extension_v2
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H.edgeSet ⊆ K.edgeSet ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      ∀ L : SimpleGraph V,
        K.edgeSet ⊆ L.edgeSet →
        WilliamsonShmoys.HasPlanarDrawingOn L →
        L.edgeSet ⊆ K.edgeSet := by sorry
