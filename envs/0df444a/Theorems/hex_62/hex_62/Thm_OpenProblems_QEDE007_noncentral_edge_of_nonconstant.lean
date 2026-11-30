-- Prove2me | Theorems.hex_62.hex_62.Thm_OpenProblems_QEDE007_noncentral_edge_of_nonconstant
-- name    : OpenProblems.QEDE007.noncentral_edge_of_nonconstant
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-28T22:43:58.873129+00:00
-- url     : https://prove2.me/theorems/62625368-efd4-5f56-8ba7-5fe92669f701
-- title:
--   QED-E007: non-central edges connect the cube surface
-- statement:
--   Let $Q_n$ be the vertex–edge graph of the $n\times n$ subdivided surface of the cube, and delete the four edges of the central plaquette of the top face and the four edges of the central plaquette of the bottom face. For every odd $n\ge3$, the remaining graph is connected on the surface. Equivalently, if a real-valued function $x$ on the grid is not constant on the surface, then there are two adjacent surface vertices $i\sim j$ joined by a non-central edge with $x(i)\ne x(j)$.
--
--   This is the combinatorial input that lets a sum of nonnegative edge contributions be strictly positive: a non-constant test vector must vary across at least one edge whose Kuramoto weight is positive.
-- source:
--   QED-E007, https://floration.github.io/QED/#QED-E007; connectivity component of the frozen-vortex reduction.

import Mathlib
import Definitions.hex_4d.hex_d1.Def_QED_E007
import Definitions.hex_f7.hex_5d.Def_QED_E007_Vortex

namespace OpenProblems.QEDE007
theorem noncentral_edge_of_nonconstant (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n)
    (x : Pt n → ℝ)
    (hx : ∃ i j : Pt n, OnSurface i ∧ OnSurface j ∧ x i ≠ x j) :
    ∃ i j : Pt n, OnSurface i ∧ OnSurface j ∧ Adj i j ∧
      ¬ IsCentralPlaquetteEdge n i j ∧ x i ≠ x j := by sorry
end OpenProblems.QEDE007
