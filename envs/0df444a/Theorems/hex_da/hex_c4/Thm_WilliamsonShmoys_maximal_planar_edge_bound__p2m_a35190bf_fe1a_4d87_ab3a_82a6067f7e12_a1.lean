-- Prove2me | Theorems.hex_da.hex_c4.Thm_WilliamsonShmoys_maximal_planar_edge_bound__p2m_a35190bf_fe1a_4d87_ab3a_82a6067f7e12_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_bound__p2m_a35190bf_fe1a_4d87_ab3a_82a6067f7e12_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T22:08:33.468377+00:00
-- url     : https://prove2.me/theorems/dac4f87d-ced1-4d69-b072-bd58087807e1
-- title:
--   Edge bound for maximal drawable graphs
-- statement:
--   A drawable graph on at least three vertices that has no drawable strict supergraph on the same vertex type has at least 3|V|−6 edges. The boundary size three gives a required lower bound of three edges. A proof can formalize Euler’s formula for the supplied drawing, show maximality forces a connected triangulation, and count edge-face incidences. This is the remaining substantive topological lemma.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Tactic

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_bound__p2m_a35190bf_fe1a_4d87_ab3a_82a6067f7e12_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : HasPlanarDrawingOn L)
    (hV : LE.le 3 (Fintype.card V))
    (hmax : ∀ M : SimpleGraph V, LE.le L M → HasPlanarDrawingOn M → LE.le M L) :
    LE.le (3 * Fintype.card V) (L.edgeSet.ncard + 6) := by sorry
