-- Prove2me | Theorems.hex_bb.hex_92.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph__p2m_ff749fca_dc51_4e6e_b241_1d544557ca96_a1
-- name    : WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_ff749fca_dc51_4e6e_b241_1d544557ca96_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T06:03:18.918637+00:00
-- url     : https://prove2.me/theorems/bb92451e-9d60-42f3-b7f6-3d267af0339e
-- title:
--   A finite planar graph has a maximal drawable supergraph
-- statement:
--   Every finite drawable simple graph has an inclusion-maximal drawable supergraph on the same vertex set.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_ff749fca_dc51_4e6e_b241_1d544557ca96_a1 {V : Type} [Fintype V] [LinearOrder V] (Y : SimpleGraph V) (hY : WilliamsonShmoys.HasPlanarDrawingOn Y) : ∃ Z : SimpleGraph V, Y ≤ Z ∧ WilliamsonShmoys.HasPlanarDrawingOn Z ∧ ∀ W : SimpleGraph V, Z ≤ W → WilliamsonShmoys.HasPlanarDrawingOn W → W = Z := by sorry
