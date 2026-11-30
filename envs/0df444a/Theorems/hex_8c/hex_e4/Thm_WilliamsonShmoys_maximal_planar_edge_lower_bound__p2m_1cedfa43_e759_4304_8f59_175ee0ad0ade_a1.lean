-- Prove2me | Theorems.hex_8c.hex_e4.Thm_WilliamsonShmoys_maximal_planar_edge_lower_bound__p2m_1cedfa43_e759_4304_8f59_175ee0ad0ade_a1
-- name    : WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_1cedfa43_e759_4304_8f59_175ee0ad0ade_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:51:06.557735+00:00
-- url     : https://prove2.me/theorems/8ce49ca9-f099-4adf-900b-33def51c5366
-- title:
--   Maximal drawable graphs attain the planar edge bound
-- statement:
--   A drawable graph on at least three vertices that has no drawable supergraph on the same vertex type has at least 3|V|−6 edges. The remaining topological work is to show that maximality excludes any nontriangular face that would allow an additional edge, then apply Euler’s formula.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_1cedfa43_e759_4304_8f59_175ee0ad0ade_a1 {V : Type} [Fintype V] [LinearOrder V] (L : SimpleGraph V) (hDraw : WilliamsonShmoys.HasPlanarDrawingOn L) (hV : 3 ≤ Fintype.card V) (hMax : ∀ M : SimpleGraph V, L ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = L) : 3 * Fintype.card V - 6 ≤ L.edgeSet.ncard := by sorry
