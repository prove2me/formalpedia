-- Prove2me | Theorems.hex_78.hex_1b.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_card_lower_bound
-- name    : WilliamsonShmoys.maximal_planar_drawing_edge_card_lower_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T17:53:25.013376+00:00
-- url     : https://prove2.me/theorems/781b7780-35b2-4c7b-8f6f-87d1d7202df9
-- title:
--   Maximal planar drawings have at least 3n minus 6 edges
-- statement:
--   A drawable finite simple graph on at least three vertices that admits no drawable supergraph on the same vertex set has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_drawing_edge_card_lower_bound
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V)
    (hCard : 3 <= Fintype.card V)
    (hT : WilliamsonShmoys.HasPlanarDrawingOn T)
    (hMax : forall R : SimpleGraph V,
      (forall u v, T.Adj u v -> R.Adj u v) ->
      WilliamsonShmoys.HasPlanarDrawingOn R -> R = T) :
    3 * Fintype.card V - 6 <= T.edgeSet.ncard := by sorry
