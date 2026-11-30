-- Prove2me | Theorems.hex_8c.hex_31.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound__p2m_64c9133b_a623_45e5_bf52_4877372e6864_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_64c9133b_a623_45e5_bf52_4877372e6864_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:57:41.986113+00:00
-- url     : https://prove2.me/theorems/8c314bc4-0fdc-4634-a839-40069b48478f
-- title:
--   Lower bound for a maximal drawable graph
-- statement:
--   A drawable simple graph on at least three vertices that is maximal among drawable graphs on the same vertex set has at least 3|V|−6 edges. Extend its drawing to a triangulation on that vertex set; maximality forces the extension to have no additional edges, and Euler’s formula gives the bound.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound__p2m_64c9133b_a623_45e5_bf52_4877372e6864_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hP : WilliamsonShmoys.HasPlanarDrawingOn P)
    (hcard : 3 <= Fintype.card V)
    (hmax : ∀ Q : SimpleGraph V,
      (∀ {u v : V}, P.Adj u v → Q.Adj u v) →
      WilliamsonShmoys.HasPlanarDrawingOn Q →
      (∀ {u v : V}, Q.Adj u v → P.Adj u v)) :
    letI : DecidableRel P.Adj := Classical.decRel P.Adj
    3 * Fintype.card V - 6 <= P.edgeFinset.card := by sorry
