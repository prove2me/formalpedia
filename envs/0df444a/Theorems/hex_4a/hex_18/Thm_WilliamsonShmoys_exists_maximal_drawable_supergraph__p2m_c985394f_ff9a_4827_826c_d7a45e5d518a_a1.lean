-- Prove2me | Theorems.hex_4a.hex_18.Thm_WilliamsonShmoys_exists_maximal_drawable_supergraph__p2m_c985394f_ff9a_4827_826c_d7a45e5d518a_a1
-- name    : WilliamsonShmoys.exists_maximal_drawable_supergraph__p2m_c985394f_ff9a_4827_826c_d7a45e5d518a_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T15:23:00.48493+00:00
-- url     : https://prove2.me/theorems/4a1806c6-a519-4f0c-8e4e-2af1a1dce2a4
-- title:
--   Existence of a maximal drawable supergraph
-- statement:
--   Every drawable finite simple graph has a drawable supergraph on the same vertex set that is maximal among drawable supergraphs under edge inclusion. The proof route is finite maximal-element selection, since there are finitely many simple graphs on the fixed vertex set and the original graph is an eligible member.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_drawable_supergraph__p2m_c985394f_ff9a_4827_826c_d7a45e5d518a_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hdraw : HasPlanarDrawingOn G) :
    letI : forall H : SimpleGraph V, DecidableRel H.Adj := fun H => Classical.decRel H.Adj
    exists N : SimpleGraph V,
      (forall u v, G.Adj u v -> N.Adj u v) /\
      HasPlanarDrawingOn N /\
      forall H : SimpleGraph V,
        (forall u v, N.Adj u v -> H.Adj u v) ->
        HasPlanarDrawingOn H -> H = N := by sorry
