-- Prove2me | Theorems.hex_48.hex_db.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound_53dddbcd_67dc_454e_b4d2_26f3b045c421
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound_53dddbcd_67dc_454e_b4d2_26f3b045c421
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T02:46:48.391516+00:00
-- url     : https://prove2.me/theorems/48db118a-aba6-4e54-b39d-edf0710069f7
-- title:
--   Lower bound for an inclusion-maximal planar graph
-- statement:
--   An inclusion-maximal graph satisfying the supplied planar drawing predicate, on at least three vertices, has at least 3|V| − 6 edges. Augment the drawing to a triangulation; maximality forces the augmentation to add no edges, and Euler’s formula with the face-boundary count gives the bound. The hypotheses retain both the drawing and maximality conditions, including at |V| = 3.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Basic
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound_53dddbcd_67dc_454e_b4d2_26f3b045c421
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hV : 3 <= Fintype.card V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hmax : ∀ N : SimpleGraph V, M ≤ N →
      WilliamsonShmoys.HasPlanarDrawingOn N → N ≤ M) :
    3 * (Fintype.card V : Int) - 6 <= (M.edgeSet.ncard : Int) := by sorry
