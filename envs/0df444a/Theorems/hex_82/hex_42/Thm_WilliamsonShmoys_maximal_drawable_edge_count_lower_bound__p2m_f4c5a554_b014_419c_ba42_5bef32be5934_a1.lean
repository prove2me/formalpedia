-- Prove2me | Theorems.hex_82.hex_42.Thm_WilliamsonShmoys_maximal_drawable_edge_count_lower_bound__p2m_f4c5a554_b014_419c_ba42_5bef32be5934_a1
-- name    : WilliamsonShmoys.maximal_drawable_edge_count_lower_bound__p2m_f4c5a554_b014_419c_ba42_5bef32be5934_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T16:44:50.487909+00:00
-- url     : https://prove2.me/theorems/82426fcb-60ea-4496-b8d2-b0018d498344
-- title:
--   Lower edge bound for an inclusion-maximal drawable graph
-- statement:
--   If a drawable simple graph on at least three vertices contains every drawable supergraph on the same vertex type, then it has at least three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_drawable_edge_count_lower_bound__p2m_f4c5a554_b014_419c_ba42_5bef32be5934_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hV : 3 <= Fintype.card V)
    (hPlanar : HasPlanarDrawingOn K)
    (hMaximal : forall H : SimpleGraph V, K <= H -> HasPlanarDrawingOn H -> H <= K) :
    letI : DecidableRel K.Adj := Classical.decRel K.Adj
    3 * Fintype.card V <= K.edgeFinset.card + 6 := by sorry
