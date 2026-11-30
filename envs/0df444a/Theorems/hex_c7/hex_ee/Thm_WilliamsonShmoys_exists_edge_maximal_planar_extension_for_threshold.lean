-- Prove2me | Theorems.hex_c7.hex_ee.Thm_WilliamsonShmoys_exists_edge_maximal_planar_extension_for_threshold
-- name    : WilliamsonShmoys.exists_edge_maximal_planar_extension_for_threshold
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T11:05:25.720281+00:00
-- url     : https://prove2.me/theorems/c7ee4c8d-ce13-4733-9c8c-52bd20c30b0d
-- title:
--   Existence of a maximal drawable extension
-- statement:
--   A drawable graph on a finite ordered vertex type has a drawable supergraph on the same vertices that is maximal under inclusion among drawable graphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.exists_edge_maximal_planar_extension_for_threshold {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) (hL : WilliamsonShmoys.HasPlanarDrawingOn L) : ∃ M : SimpleGraph V, L ≤ M ∧ WilliamsonShmoys.HasPlanarDrawingOn M ∧ ∀ N : SimpleGraph V, M ≤ N → WilliamsonShmoys.HasPlanarDrawingOn N → N = M := by sorry
