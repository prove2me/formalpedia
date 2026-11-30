-- Prove2me | Theorems.hex_a6.hex_16.Thm_WilliamsonShmoys_planar_connected_supergraph
-- name    : WilliamsonShmoys.planar_connected_supergraph
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T09:00:36.784135+00:00
-- url     : https://prove2.me/theorems/a616a426-ad50-4656-af80-42bbc6764b81
-- title:
--   Connected planar supergraph existence
-- statement:
--   Every finite planar graph on at least three vertices has a connected planar supergraph on the same vertex set. This isolates the geometric augmentation step; the parent obtains the edge-count inequality by monotonicity of the finite edge set.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_connected_supergraph
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hCard : 3 ≤ Fintype.card V)
    (hP : WilliamsonShmoys.HasPlanarDrawingOn P) :
    ∃ Q : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn Q ∧
      Q.Connected ∧
      P ≤ Q := by
  sorry
