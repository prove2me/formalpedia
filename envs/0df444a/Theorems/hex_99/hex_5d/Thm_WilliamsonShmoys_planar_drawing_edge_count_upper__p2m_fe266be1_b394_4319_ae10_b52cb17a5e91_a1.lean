-- Prove2me | Theorems.hex_99.hex_5d.Thm_WilliamsonShmoys_planar_drawing_edge_count_upper__p2m_fe266be1_b394_4319_ae10_b52cb17a5e91_a1
-- name    : WilliamsonShmoys.planar_drawing_edge_count_upper__p2m_fe266be1_b394_4319_ae10_b52cb17a5e91_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T20:36:16.660931+00:00
-- url     : https://prove2.me/theorems/995d10de-47ee-435a-934d-01813f1b413a
-- title:
--   Planar drawing edge count upper bound
-- statement:
--   Any graph with the supplied planar drawing on at least three vertices has at most `3 * |V| - 6` edges. This removes the upper-bound half of the target. Prove it by connecting components in the planar drawing as needed, applying Euler's formula, and bounding face edge incidences; handle exceptional small or disconnected cases under the exact `|V| ≥ 3` assumption.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_edge_count_upper__p2m_fe266be1_b394_4319_ae10_b52cb17a5e91_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hCard : 3 ≤ Fintype.card V) :
    M.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by sorry
