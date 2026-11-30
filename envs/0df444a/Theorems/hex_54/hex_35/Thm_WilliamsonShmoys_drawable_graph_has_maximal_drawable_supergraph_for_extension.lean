-- Prove2me | Theorems.hex_54.hex_35.Thm_WilliamsonShmoys_drawable_graph_has_maximal_drawable_supergraph_for_extension
-- name    : WilliamsonShmoys.drawable_graph_has_maximal_drawable_supergraph_for_extension
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T13:21:29.956173+00:00
-- url     : https://prove2.me/theorems/54353770-d7b6-4068-99ca-bfd7519767fd
-- title:
--   Existence of a maximal drawable supergraph
-- statement:
--   Every drawable graph on a finite ordered vertex type has a drawable supergraph maximal among drawable supergraphs on that same vertex set. The finite vertex type and the fact that a simple graph has only finitely many possible edges make this a finite maximality argument; no vertex-count lower bound is needed.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.drawable_graph_has_maximal_drawable_supergraph_for_extension
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K) :
    ∃ L : SimpleGraph V,
      K ≤ L ∧ WilliamsonShmoys.HasPlanarDrawingOn L ∧
        ∀ M : SimpleGraph V, L ≤ M →
          WilliamsonShmoys.HasPlanarDrawingOn M → M ≤ L := by sorry
