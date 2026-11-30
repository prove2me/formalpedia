-- Prove2me | Theorems.hex_86.hex_cf.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph_for_edge_bound_50a3c5c3
-- name    : WilliamsonShmoys.exists_maximal_planar_supergraph_for_edge_bound_50a3c5c3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T12:31:52.313885+00:00
-- url     : https://prove2.me/theorems/86cf5e18-730a-4b7e-8ffe-342d2e411205
-- title:
--   Finite inclusion-maximal drawable extension
-- statement:
--   Every drawable graph on a finite vertex type has a drawable supergraph that is inclusion-maximal among drawable supergraphs on the same vertices.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_planar_supergraph_for_edge_bound_50a3c5c3
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hPdraw : WilliamsonShmoys.HasPlanarDrawingOn P) :
    ∃ Q : SimpleGraph V,
      P ≤ Q ∧
      WilliamsonShmoys.HasPlanarDrawingOn Q ∧
      ∀ R : SimpleGraph V,
        Q ≤ R → WilliamsonShmoys.HasPlanarDrawingOn R → R ≤ Q := by sorry
