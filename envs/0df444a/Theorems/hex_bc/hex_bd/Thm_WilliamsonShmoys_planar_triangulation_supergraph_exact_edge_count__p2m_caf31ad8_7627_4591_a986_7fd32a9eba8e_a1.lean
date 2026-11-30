-- Prove2me | Theorems.hex_bc.hex_bd.Thm_WilliamsonShmoys_planar_triangulation_supergraph_exact_edge_count__p2m_caf31ad8_7627_4591_a986_7fd32a9eba8e_a1
-- name    : WilliamsonShmoys.planar_triangulation_supergraph_exact_edge_count__p2m_caf31ad8_7627_4591_a986_7fd32a9eba8e_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:30:29.670998+00:00
-- url     : https://prove2.me/theorems/bcbd7a83-d291-4735-8d53-f72682e52b0d
-- title:
--   Triangulation completion with exact edge count
-- statement:
--   Every drawable simple graph on a finite linearly ordered vertex type with at least three vertices has a drawable supergraph on the same vertex set with exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_triangulation_supergraph_exact_edge_count__p2m_caf31ad8_7627_4591_a986_7fd32a9eba8e_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ (N : SimpleGraph V) (dN : DecidableRel N.Adj),
      M ≤ N ∧
      WilliamsonShmoys.HasPlanarDrawingOn N ∧
      (letI : DecidableRel N.Adj := dN;
        N.edgeFinset.card = 3 * Fintype.card V - 6) := by sorry
