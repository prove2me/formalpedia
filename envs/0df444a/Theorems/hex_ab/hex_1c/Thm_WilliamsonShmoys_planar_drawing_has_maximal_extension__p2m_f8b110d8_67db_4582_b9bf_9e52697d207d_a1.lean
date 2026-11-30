-- Prove2me | Theorems.hex_ab.hex_1c.Thm_WilliamsonShmoys_planar_drawing_has_maximal_extension__p2m_f8b110d8_67db_4582_b9bf_9e52697d207d_a1
-- name    : WilliamsonShmoys.planar_drawing_has_maximal_extension__p2m_f8b110d8_67db_4582_b9bf_9e52697d207d_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T15:44:50.981909+00:00
-- url     : https://prove2.me/theorems/ab1cae90-c11b-4c24-89a5-902bee09aeec
-- title:
--   Finite maximal drawable supergraph
-- statement:
--   Every drawable graph on a finite ordered vertex type has a drawable supergraph that is maximal among drawable supergraphs on that same vertex type.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_has_maximal_extension__p2m_f8b110d8_67db_4582_b9bf_9e52697d207d_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (R : SimpleGraph V) (hR : WilliamsonShmoys.HasPlanarDrawingOn R)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ S : SimpleGraph V, R ≤ S ∧ WilliamsonShmoys.HasPlanarDrawingOn S ∧
      ∀ T : SimpleGraph V, S ≤ T → WilliamsonShmoys.HasPlanarDrawingOn T → T = S := by sorry
