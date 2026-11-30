-- Prove2me | Theorems.hex_58.hex_17.Thm_WilliamsonShmoys_completion_maximal_edge_count_e7f6fb70
-- name    : WilliamsonShmoys.completion_maximal_edge_count_e7f6fb70
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T19:19:10.235354+00:00
-- url     : https://prove2.me/theorems/58175b1d-a153-41c0-9a66-d5e759d3d2be
-- title:
--   A maximal planar completion has 3n minus 6 edges
-- statement:
--   A finite drawn graph on at least three vertices that cannot be enlarged by adding edges while preserving a drawing has exactly 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.completion_maximal_edge_count_e7f6fb70
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ K : SimpleGraph V,
      (∀ ⦃u v⦄, H.Adj u v → K.Adj u v) →
      WilliamsonShmoys.HasPlanarDrawingOn K →
      ∀ ⦃u v⦄, K.Adj u v → H.Adj u v) :
    H.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
