-- Prove2me | Theorems.hex_c4.hex_b4.Thm_WilliamsonShmoys_maximal_planar_edge_count_repair_271d2eb8_0883_4afb_88e9_925bc682e12d
-- name    : WilliamsonShmoys.maximal_planar_edge_count_repair_271d2eb8_0883_4afb_88e9_925bc682e12d
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T21:25:28.553243+00:00
-- url     : https://prove2.me/theorems/c4b460a7-27d6-4a76-80cd-b98fc5d6f02c
-- title:
--   Maximal drawable graphs have the triangulation edge count
-- statement:
--   A drawable simple graph on at least three vertices that has no proper drawable supergraph on the same vertex set has exactly $3|V|-6$ edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_repair_271d2eb8_0883_4afb_88e9_925bc682e12d
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hKplanar : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hKmax : ∀ L : SimpleGraph V,
      K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L = K) :
    K.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
