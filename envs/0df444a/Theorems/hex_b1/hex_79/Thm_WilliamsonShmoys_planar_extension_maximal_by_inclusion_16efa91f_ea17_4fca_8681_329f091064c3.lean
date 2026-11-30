-- Prove2me | Theorems.hex_b1.hex_79.Thm_WilliamsonShmoys_planar_extension_maximal_by_inclusion_16efa91f_ea17_4fca_8681_329f091064c3
-- name    : WilliamsonShmoys.planar_extension_maximal_by_inclusion_16efa91f_ea17_4fca_8681_329f091064c3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T01:33:43.773265+00:00
-- url     : https://prove2.me/theorems/b17983ed-c804-42e3-bf4a-750994273c53
-- title:
--   Existence of a maximal drawable extension
-- statement:
--   Every drawable simple graph on a finite vertex type has a drawable supergraph on the same vertices that is maximal under inclusion among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_extension_maximal_by_inclusion_16efa91f_ea17_4fca_8681_329f091064c3
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L) :
    exists M : SimpleGraph V, L <= M /\
      WilliamsonShmoys.HasPlanarDrawingOn M /\
      forall N : SimpleGraph V, M <= N ->
        WilliamsonShmoys.HasPlanarDrawingOn N -> N = M := by sorry
