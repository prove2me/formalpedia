-- Prove2me | Theorems.hex_83.hex_30.Thm_WilliamsonShmoys_planar_drawing_edge_bound_for_face_inequalities
-- name    : WilliamsonShmoys.planar_drawing_edge_bound_for_face_inequalities
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T12:24:39.001315+00:00
-- url     : https://prove2.me/theorems/833020de-b458-4aff-a554-ec66f391f5e9
-- title:
--   Simple planar edge bound for the face inequality
-- statement:
--   A connected simple graph on at least three vertices with the supplied crossing-free drawing has at most 3V − 6 edges. A proof can count the two directed sides of each edge in face boundaries, show each face boundary has length at least three under these hypotheses, and combine the count with Euler’s formula.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_edge_bound_for_face_inequalities
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hconn : K.Connected)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hV : 3 <= Fintype.card V) :
    K.edgeSet.ncard + 6 <= 3 * Fintype.card V := by sorry
