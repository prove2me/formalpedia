-- Prove2me | Theorems.hex_ba.hex_26.Thm_WilliamsonShmoys_planar_drawing_add_bridge_between_components__p2m_6542605d_05b7_4349_89df_2d6e0eb6b2d4_a2
-- name    : WilliamsonShmoys.planar_drawing_add_bridge_between_components__p2m_6542605d_05b7_4349_89df_2d6e0eb6b2d4_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:43:13.136393+00:00
-- url     : https://prove2.me/theorems/ba26c1d0-6e77-4c7c-aa33-77d1fdc6fec8
-- title:
--   Add a planar bridge between distinct components
-- statement:
--   A disconnected planar graph on at least three vertices can be extended to a planar graph by adding an edge between vertices in different connected components. The size hypothesis excludes the empty-vertex counterexample to the earlier child statement. A proof can redraw the components in separated regions and route the bridge through the exterior.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_add_bridge_between_components__p2m_6542605d_05b7_4349_89df_2d6e0eb6b2d4_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hplanar : HasPlanarDrawingOn K)
    (hcard : 3 <= Fintype.card V)
    (hdisconnected : ¬ K.Connected) :
    ∃ L : SimpleGraph V,
      K.edgeSet ⊆ L.edgeSet ∧
      (∃ u v, ¬ K.Reachable u v ∧ L.Adj u v) ∧
      HasPlanarDrawingOn L := by sorry
