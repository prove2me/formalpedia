-- Prove2me | Theorems.hex_9c.hex_07.Thm_WilliamsonShmoys_exists_planar_triangulation_completion__p2m_7eac73df_a948_4c33_96ae_30ffe17dadaf_a1
-- name    : WilliamsonShmoys.exists_planar_triangulation_completion__p2m_7eac73df_a948_4c33_96ae_30ffe17dadaf_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:53:32.606878+00:00
-- url     : https://prove2.me/theorems/9c07cfc8-fca3-44bb-9466-8248a8f68ed4
-- title:
--   Planar triangulation completion
-- statement:
--   Every finite simple graph with at least three vertices and a crossing-free drawing has a planar supergraph on the same vertex set whose edge count is exactly 3|V|−6.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.exists_planar_triangulation_completion__p2m_7eac73df_a948_4c33_96ae_30ffe17dadaf_a1 {V : Type} [Fintype V] [LinearOrder V] (M : SimpleGraph V) (hplanar : WilliamsonShmoys.HasPlanarDrawingOn M) (hcard : 3 <= Fintype.card V) : ∃ M' : SimpleGraph V, M ≤ M' ∧ WilliamsonShmoys.HasPlanarDrawingOn M' ∧ 3 * Fintype.card V = M'.edgeSet.ncard + 6 := by sorry
