-- Prove2me | Theorems.hex_4d.hex_bc.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_faceOf_row
-- name    : KleeWalkup67.FiveStep.ncard_extremePoints_faceOf_row
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:05:51.560624+00:00
-- url     : https://prove2.me/theorems/4dbce190-e8c3-5f91-903b-1c9a6bf4c47a
-- title:
--   Each edge of a bounded 2-dimensional facet presentation has exactly two vertices
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$ and $e_1,\dots,e_n \in \mathbb{R}$ be a bounded facet presentation: $P = \{x : \langle c_i, x\rangle \le e_i\}$ has nonempty interior, every row is irredundant, and $P$ is bounded. Then for every row $i$ the face $F_i = \{x \in P : \langle c_i, x\rangle = e_i\}$ has exactly two extreme points, and both are extreme points (vertices) of $P$.
--
--   Proof. $F_i$ is closed and convex (an intersection of closed halfspaces and hyperplanes), bounded as a subset of $P$, and $1$-dimensional. A closed convex bounded $1$-dimensional subset of the plane has exactly two extreme points, and extreme points of a face are extreme points of the polyhedron.
-- source:
--   Reduction on the platform: the statement follows from the three Proved platform theorems KleeWalkup67.FiveStep.dim_faceOf_eq_one, KleeWalkup67.FiveStep.extremePoints_faceOf_subset and KleeWalkup67.FiveStep.ncard_extremePoints_of_dim_one, together with the elementary convexity and closedness of Hirsch.Hpoly and faceOf. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem ncard_extremePoints_faceOf_row {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) (i : Fin n) :
    (Set.extremePoints ℝ (faceOf c e {i})).ncard = 2 ∧
      Set.extremePoints ℝ (faceOf c e {i}) ⊆ Set.extremePoints ℝ (Hirsch.Hpoly c e) := by
  sorry

end KleeWalkup67.FiveStep
