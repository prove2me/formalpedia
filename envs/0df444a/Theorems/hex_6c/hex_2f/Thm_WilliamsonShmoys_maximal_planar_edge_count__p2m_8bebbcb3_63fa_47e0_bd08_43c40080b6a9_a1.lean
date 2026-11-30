-- Prove2me | Theorems.hex_6c.hex_2f.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_8bebbcb3_63fa_47e0_bd08_43c40080b6a9_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_8bebbcb3_63fa_47e0_bd08_43c40080b6a9_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T23:59:21.688382+00:00
-- url     : https://prove2.me/theorems/6c2fd8cd-5f03-4713-95f5-290dacd849f4
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable graph on at least three vertices that has no strictly larger drawable supergraph on the same vertices has exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_8bebbcb3_63fa_47e0_bd08_43c40080b6a9_a1 {V : Type} [Fintype V] [LinearOrder V] (N : SimpleGraph V) (hN : HasPlanarDrawingOn N) (hV : 3 ≤ Fintype.card V) (hmax : ∀ K : SimpleGraph V, N ≤ K → HasPlanarDrawingOn K → K = N) : N.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
