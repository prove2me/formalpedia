-- Prove2me | Theorems.hex_85.hex_d5.Thm_WilliamsonShmoys_maximal_drawable_supergraph_for_augmentation_2fefb580
-- name    : WilliamsonShmoys.maximal_drawable_supergraph_for_augmentation_2fefb580
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T17:24:36.691823+00:00
-- url     : https://prove2.me/theorems/85d55ea1-4fd3-4739-a3d4-0b143e23dfd8
-- title:
--   A finite drawable graph has a maximal drawable extension
-- statement:
--   Every drawable graph on a finite vertex type is contained in a drawable supergraph that is maximal under edge inclusion.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_supergraph_for_augmentation_2fefb580
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hGdraw : WilliamsonShmoys.HasPlanarDrawingOn G) :
    ∃ U : SimpleGraph V,
      G ≤ U ∧ WilliamsonShmoys.HasPlanarDrawingOn U ∧
        ∀ W : SimpleGraph V,
          U ≤ W → WilliamsonShmoys.HasPlanarDrawingOn W → W = U := by sorry
