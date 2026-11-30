-- Prove2me | Theorems.hex_81.hex_7f.Thm_WilliamsonShmoys_planar_drawing_maximal_supergraph_for_completion_20261026
-- name    : WilliamsonShmoys.planar_drawing_maximal_supergraph_for_completion_20261026
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T01:05:10.910908+00:00
-- url     : https://prove2.me/theorems/817f4dcf-f2ac-491a-b499-db264adeef2d
-- title:
--   Existence of a maximal drawable supergraph for completion
-- statement:
--   Every drawable graph on a finite vertex type has a drawable supergraph on the same vertices that has no strictly larger drawable supergraph. This removes the finite maximality selection from the parent. A proof can maximize edge count over the finite type of simple graphs on V, restricting to drawable supergraphs of L; the set is nonempty because it contains L. If a drawable N extends the maximizer M, maximality of the edge count forces equal edge sets and hence N = M.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_maximal_supergraph_for_completion_20261026
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L) :
    ∃ M : SimpleGraph V,
      L ≤ M ∧ WilliamsonShmoys.HasPlanarDrawingOn M ∧
        ∀ N : SimpleGraph V, M ≤ N →
          WilliamsonShmoys.HasPlanarDrawingOn N → N = M := by
  sorry
