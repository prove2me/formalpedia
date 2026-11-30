-- Prove2me | Theorems.hex_c7.hex_8f.Thm_WilliamsonShmoys_drawable_supergraph_edge_bound
-- name    : WilliamsonShmoys.drawable_supergraph_edge_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T20:18:46.823777+00:00
-- url     : https://prove2.me/theorems/c78fb73c-d326-40e0-9d98-620813a2d60e
-- title:
--   Planar drawing has a dense drawable supergraph
-- statement:
--   Every graph with a crossing-free drawing on a finite ordered vertex type of size at least three has a drawable supergraph on the same vertices with at least 3|V|−6 edges. The size condition is needed for the planar triangulation bound; at size three, a triangle supplies the boundary case.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.drawable_supergraph_edge_bound
    {V : Type} [Fintype V] [LinearOrder V] (T : SimpleGraph V)
    (hdraw : HasPlanarDrawingOn T) (hV : 3 ≤ Fintype.card V) :
    ∃ U : SimpleGraph V, T ≤ U ∧ HasPlanarDrawingOn U ∧
      3 * Fintype.card V ≤ U.edgeSet.ncard + 6 := by sorry
