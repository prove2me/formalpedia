-- Prove2me | Theorems.hex_70.hex_f8.Thm_WilliamsonShmoys_planar_drawing_has_maximal_drawable_extension__p2m_64f9a932_9abc_4892_8345_6d855cf8c7f4_a1
-- name    : WilliamsonShmoys.planar_drawing_has_maximal_drawable_extension__p2m_64f9a932_9abc_4892_8345_6d855cf8c7f4_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T16:38:09.262598+00:00
-- url     : https://prove2.me/theorems/70f84f17-dac3-4815-92df-56beadc09612
-- title:
--   Finite maximal drawable extension
-- statement:
--   Every drawable graph on a finite linearly ordered vertex type has a drawable supergraph on the same vertices that is maximal among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_has_maximal_drawable_extension__p2m_64f9a932_9abc_4892_8345_6d855cf8c7f4_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (hN : HasPlanarDrawingOn N) :
    ∃ K : SimpleGraph V, N ≤ K ∧ HasPlanarDrawingOn K ∧
      ∀ L : SimpleGraph V, K ≤ L → HasPlanarDrawingOn L → L ≤ K := by
  sorry
