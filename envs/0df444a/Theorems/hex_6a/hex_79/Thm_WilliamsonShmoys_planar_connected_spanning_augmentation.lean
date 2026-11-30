-- Prove2me | Theorems.hex_6a.hex_79.Thm_WilliamsonShmoys_planar_connected_spanning_augmentation
-- name    : WilliamsonShmoys.planar_connected_spanning_augmentation
-- status  : Disproved
-- author  : @Eyal1990
-- created : 2026-10-27T21:05:16.624462+00:00
-- url     : https://prove2.me/theorems/6a79d458-fb60-4d6d-bad9-b860d422e6a1
-- title:
--   Connected planar spanning augmentation
-- statement:
--   Extend a disconnected graph with a crossing-free drawing to a connected spanning supergraph with a crossing-free drawing.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_connected_spanning_augmentation
    {V : Type} [Fintype V] [LinearOrder V] (T : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn T) (hnotconn : ¬ T.Connected) :
    ∃ H : SimpleGraph V, T ≤ H ∧ H.Connected ∧ WilliamsonShmoys.HasPlanarDrawingOn H := by sorry
