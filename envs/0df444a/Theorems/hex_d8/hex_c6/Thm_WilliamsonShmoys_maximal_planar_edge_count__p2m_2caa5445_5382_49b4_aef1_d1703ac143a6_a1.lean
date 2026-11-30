-- Prove2me | Theorems.hex_d8.hex_c6.Thm_WilliamsonShmoys_maximal_planar_edge_count__p2m_2caa5445_5382_49b4_aef1_d1703ac143a6_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_count__p2m_2caa5445_5382_49b4_aef1_d1703ac143a6_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T18:57:59.092398+00:00
-- url     : https://prove2.me/theorems/d8c6ec37-9497-4022-a1c3-e053f306de5e
-- title:
--   Edge count of an inclusion-maximal planar drawing
-- statement:
--   A simple graph on at least three vertices that has a crossing-free drawing and admits no proper planar supergraph on the same vertices has exactly 3n − 6 edges. The n=3 boundary case is included.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count__p2m_2caa5445_5382_49b4_aef1_d1703ac143a6_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hCard : 3 ≤ Fintype.card V)
    (hmax : ∀ K : SimpleGraph V,
      H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = H) :
    H.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  sorry
