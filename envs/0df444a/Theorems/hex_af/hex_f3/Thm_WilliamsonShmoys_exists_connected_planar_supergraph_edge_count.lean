-- Prove2me | Theorems.hex_af.hex_f3.Thm_WilliamsonShmoys_exists_connected_planar_supergraph_edge_count
-- name    : WilliamsonShmoys.exists_connected_planar_supergraph_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T10:38:57.988759+00:00
-- url     : https://prove2.me/theorems/aff3f379-bcfc-4626-b714-ca51aad05174
-- title:
--   Connected planar supergraph preserving edge count
-- statement:
--   For a finite graph with at least three vertices and a crossing-free drawing, add edges between components to obtain a connected graph on the same vertices that still has a crossing-free drawing and has at least as many edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.exists_connected_planar_supergraph_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (X : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn X)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ Y : SimpleGraph V,
      X.edgeSet.ncard ≤ Y.edgeSet.ncard ∧
      Y.Connected ∧ WilliamsonShmoys.HasPlanarDrawingOn Y := by sorry
