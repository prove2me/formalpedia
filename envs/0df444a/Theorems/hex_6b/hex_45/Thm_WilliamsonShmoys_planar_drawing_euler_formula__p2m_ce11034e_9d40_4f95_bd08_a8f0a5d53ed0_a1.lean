-- Prove2me | Theorems.hex_6b.hex_45.Thm_WilliamsonShmoys_planar_drawing_euler_formula__p2m_ce11034e_9d40_4f95_bd08_a8f0a5d53ed0_a1
-- name    : WilliamsonShmoys.planar_drawing_euler_formula__p2m_ce11034e_9d40_4f95_bd08_a8f0a5d53ed0_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T21:04:42.146963+00:00
-- url     : https://prove2.me/theorems/6b45a884-919c-4487-8ca1-7e155bbee1b3
-- title:
--   Euler face count for a connected planar drawing
-- statement:
--   A finite connected graph with the supplied crossing-free drawing has a natural number of faces satisfying Euler’s formula. This isolates the topological Euler-characteristic step; it does not impose a lower bound on the number of vertices.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_euler_formula__p2m_ce11034e_9d40_4f95_bd08_a8f0a5d53ed0_a1 {V : Type} [Fintype V] [LinearOrder V] (M : SimpleGraph V) [DecidableRel M.Adj] (hM : WilliamsonShmoys.HasPlanarDrawingOn M) (hconn : M.Connected) : ∃ f : Nat, Fintype.card V + f = M.edgeFinset.card + 2 := by sorry
