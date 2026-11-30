-- Prove2me | Theorems.hex_85.hex_10.Thm_WilliamsonShmoys_maximal_planar_edge_count_upper_bound_retry_646b0e38
-- name    : WilliamsonShmoys.maximal_planar_edge_count_upper_bound_retry_646b0e38
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T13:10:54.994484+00:00
-- url     : https://prove2.me/theorems/851020a9-70e4-46c6-9d4f-5e2f751e33db
-- title:
--   Planar simple graph edge upper bound
-- statement:
--   For a finite simple graph with the supplied crossing-free drawing and at least three vertices, the edge count is at most 3|V|−6. The maximality hypothesis is carried through to match the parent’s assumptions. A proof route is Euler’s formula and face-boundary counting, with disconnected graphs and small components handled explicitly.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_upper_bound_retry_646b0e38
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hmax : ∀ N : SimpleGraph V, M <= N → WilliamsonShmoys.HasPlanarDrawingOn N → N <= M) :
    M.edgeSet.ncard + 6 <= 3 * Fintype.card V := by sorry
