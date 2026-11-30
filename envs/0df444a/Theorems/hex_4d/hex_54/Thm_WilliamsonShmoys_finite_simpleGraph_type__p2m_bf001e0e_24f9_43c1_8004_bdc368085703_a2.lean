-- Prove2me | Theorems.hex_4d.hex_54.Thm_WilliamsonShmoys_finite_simpleGraph_type__p2m_bf001e0e_24f9_43c1_8004_bdc368085703_a2
-- name    : WilliamsonShmoys.finite_simpleGraph_type__p2m_bf001e0e_24f9_43c1_8004_bdc368085703_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:16:06.366978+00:00
-- url     : https://prove2.me/theorems/4d5419cc-334d-4511-ba00-cd67833cb0e2
-- title:
--   Graphs on a finite vertex type form a finite type
-- statement:
--   There are only finitely many simple graphs on a finite vertex type.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
set_option autoImplicit false

theorem WilliamsonShmoys.finite_simpleGraph_type__p2m_bf001e0e_24f9_43c1_8004_bdc368085703_a2 {V : Type} [Fintype V] [DecidableEq V] : Finite (SimpleGraph V) := by sorry
