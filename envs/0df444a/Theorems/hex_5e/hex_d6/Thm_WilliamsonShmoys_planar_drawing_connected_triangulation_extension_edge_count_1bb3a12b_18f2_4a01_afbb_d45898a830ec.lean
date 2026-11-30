-- Prove2me | Theorems.hex_5e.hex_d6.Thm_WilliamsonShmoys_planar_drawing_connected_triangulation_extension_edge_count_1bb3a12b_18f2_4a01_afbb_d45898a830ec
-- name    : WilliamsonShmoys.planar_drawing_connected_triangulation_extension_edge_count_1bb3a12b_18f2_4a01_afbb_d45898a830ec
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T17:37:31.214029+00:00
-- url     : https://prove2.me/theorems/5ed61c52-02e6-498b-bd86-a784d0948c04
-- title:
--   Edge count of a triangulating extension of a connected planar drawing
-- statement:
--   Every connected graph with at least three vertices and a supplied crossing-free drawing has a same-vertex supergraph with exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_connected_triangulation_extension_edge_count_1bb3a12b_18f2_4a01_afbb_d45898a830ec
    {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (hdraw : HasPlanarDrawingOn G) (hconn : G.Connected)
    (hV : 3 <= Fintype.card V) :
    ∃ H : SimpleGraph V,
      (∀ u v, G.Adj u v → H.Adj u v) ∧
      H.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  sorry
