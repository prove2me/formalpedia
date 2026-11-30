-- Prove2me | Theorems.hex_c0.hex_1d.Thm_WilliamsonShmoys_maximal_planar_supergraph_d107398d
-- name    : WilliamsonShmoys.maximal_planar_supergraph_d107398d
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T12:11:10.822911+00:00
-- url     : https://prove2.me/theorems/c01d0be8-cd9b-408b-95e5-0ca8172a2858
-- title:
--   Finite maximal drawable supergraph
-- statement:
--   Every drawable finite graph has a drawable supergraph that is maximal among drawable supergraphs on the same vertices. This removes the finite-choice step from the parent and requires no lower bound on the vertex count. Prove it by choosing a candidate with maximum edge count; any proper supergraph has strictly more edges. This is a finite maximization argument, separate from the planar topology.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_supergraph_d107398d
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn K) :
    exists H : SimpleGraph V,
      K <= H /\
      WilliamsonShmoys.HasPlanarDrawingOn H /\
      forall J : SimpleGraph V, H <= J ->
        WilliamsonShmoys.HasPlanarDrawingOn J -> J = H := by sorry
