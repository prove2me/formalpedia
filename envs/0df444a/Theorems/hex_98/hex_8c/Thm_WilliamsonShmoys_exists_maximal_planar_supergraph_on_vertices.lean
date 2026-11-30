-- Prove2me | Theorems.hex_98.hex_8c.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph_on_vertices
-- name    : WilliamsonShmoys.exists_maximal_planar_supergraph_on_vertices
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T09:05:12.739801+00:00
-- url     : https://prove2.me/theorems/988c475c-5bbe-4812-a436-f5326755fad4
-- title:
--   Maximal drawable supergraph on the same vertices
-- statement:
--   A drawable graph on a finite ordered vertex type has a drawable supergraph on the same vertices that has no drawable strict supergraph.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_planar_supergraph_on_vertices
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hV : 3 <= Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K) :
    exists L : SimpleGraph V,
      K <= L ∧ WilliamsonShmoys.HasPlanarDrawingOn L ∧
        ∀ M : SimpleGraph V,
          L <= M → WilliamsonShmoys.HasPlanarDrawingOn M → M = L := by sorry
