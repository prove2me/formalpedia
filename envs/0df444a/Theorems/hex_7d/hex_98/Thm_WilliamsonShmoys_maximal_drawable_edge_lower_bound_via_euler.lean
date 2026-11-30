-- Prove2me | Theorems.hex_7d.hex_98.Thm_WilliamsonShmoys_maximal_drawable_edge_lower_bound_via_euler
-- name    : WilliamsonShmoys.maximal_drawable_edge_lower_bound_via_euler
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T04:44:36.748745+00:00
-- url     : https://prove2.me/theorems/7d98dfa5-8036-49d2-86fc-c19578c8202f
-- title:
--   A maximal drawable graph has the planar edge lower bound by Euler counting
-- statement:
--   A drawable graph on at least three vertices that admits no strictly larger drawable supergraph on those vertices has at least 3|V|−6 edges. The independent proof route is to use maximality to establish connectedness and triangular faces for the induced plane embedding, then count vertices, edges, and faces with Euler's formula. The |V| = 3 boundary is included and yields the complete graph with equality.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_edge_lower_bound_via_euler
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hCard : 3 ≤ Fintype.card V)
    (hMax : ∀ L : SimpleGraph V, K ≤ L →
      WilliamsonShmoys.HasPlanarDrawingOn L → L ≤ K) :
    3 * Fintype.card V ≤ K.edgeSet.ncard + 6 := by sorry
