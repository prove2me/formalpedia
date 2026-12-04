-- Prove2me | Theorems.hex_7c.hex_c2.Thm_WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a1
-- name    : WilliamsonShmoys.planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T06:47:40.782267+00:00
-- url     : https://prove2.me/theorems/7cc2ca11-aac8-4bb6-b15d-924fb530d80c
-- title:
--   Extend a planar graph when its edge count is below the maximum
-- statement:
--   If a drawable graph on at least three vertices has fewer than 3|V|−6 edges, it has a drawable strict supergraph on the same vertices. A proof can augment the drawing face by face, adding a missing diagonal wherever a face is not yet triangular; boundary cases involving disconnected graphs, bridges, and repeated face-boundary vertices must be handled in that augmentation argument.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hP : HasPlanarDrawingOn P)
    (hEdge : (letI : DecidableRel P.Adj := Classical.decRel P.Adj;
      P.edgeFinset.card + 6 < 3 * Fintype.card V)) :
    ∃ Q : SimpleGraph V, P ≤ Q ∧ ¬ Q ≤ P ∧ HasPlanarDrawingOn Q := by sorry
