-- Prove2me | Theorems.hex_5f.hex_6d.Thm_WilliamsonShmoys_planar_drawable_maximal_extension
-- name    : WilliamsonShmoys.planar_drawable_maximal_extension
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T05:33:10.795655+00:00
-- url     : https://prove2.me/theorems/5f6db6d7-6e75-4643-a8a2-82df0e322ebb
-- title:
--   Finite maximal drawable supergraph
-- statement:
--   Every drawable finite simple graph has a drawable supergraph on the same vertices that is maximal under edge inclusion among drawable graphs on those vertices. Choose a drawable supergraph with the greatest number of edges; any drawable supergraph of it must have the same edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawable_maximal_extension
    {V : Type} [Fintype V] [LinearOrder V]
    (Q : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn Q) :
    ∃ R : SimpleGraph V,
      (∀ {u v}, Q.Adj u v → R.Adj u v) ∧
      WilliamsonShmoys.HasPlanarDrawingOn R ∧
      (∀ S : SimpleGraph V,
        (∀ {u v}, R.Adj u v → S.Adj u v) →
        WilliamsonShmoys.HasPlanarDrawingOn S → S = R) := by sorry
