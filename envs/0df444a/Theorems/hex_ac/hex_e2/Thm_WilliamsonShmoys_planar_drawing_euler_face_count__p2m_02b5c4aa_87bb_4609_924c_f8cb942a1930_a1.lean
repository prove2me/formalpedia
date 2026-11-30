-- Prove2me | Theorems.hex_ac.hex_e2.Thm_WilliamsonShmoys_planar_drawing_euler_face_count__p2m_02b5c4aa_87bb_4609_924c_f8cb942a1930_a1
-- name    : WilliamsonShmoys.planar_drawing_euler_face_count__p2m_02b5c4aa_87bb_4609_924c_f8cb942a1930_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:56:15.380233+00:00
-- url     : https://prove2.me/theorems/ace2de8d-ca09-4ab7-a5a6-85c316a93f44
-- title:
--   Euler face count for a connected planar drawing
-- statement:
--   A connected finite graph with the supplied crossing-free drawing has a natural-number face count satisfying Euler’s formula. The drawing and connectedness provide the plane embedding and Euler characteristic argument; the child removes that topological construction from the parent.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_euler_face_count__p2m_02b5c4aa_87bb_4609_924c_f8cb942a1930_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hconn : G.Connected) :
    ∃ f : ℕ, Fintype.card V + f = G.edgeSet.ncard + 2 := by sorry
