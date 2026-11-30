-- Prove2me | Theorems.hex_b4.hex_44.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph_same_vertices_repair3_179e6262
-- name    : WilliamsonShmoys.exists_maximal_planar_supergraph_same_vertices_repair3_179e6262
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T02:57:50.090801+00:00
-- url     : https://prove2.me/theorems/b4446d24-fa2d-4bdd-8dc8-c19074e047b9
-- title:
--   Finite maximal drawable supergraph on the same vertices
-- statement:
--   Every drawable graph on a finite vertex type has a drawable supergraph on those same vertices that is inclusion-maximal among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_planar_supergraph_same_vertices_repair3_179e6262 {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hH : WilliamsonShmoys.HasPlanarDrawingOn H) : ∃ J : SimpleGraph V, H ≤ J ∧ WilliamsonShmoys.HasPlanarDrawingOn J ∧ ∀ K : SimpleGraph V, J ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = J := by sorry
