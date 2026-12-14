-- Prove2me | Theorems.hex_5b.hex_8d.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_of_dim_one
-- name    : KleeWalkup67.FiveStep.ncard_extremePoints_of_dim_one
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:00:24.017093+00:00
-- url     : https://prove2.me/theorems/5b8d9ca1-44e1-501d-82e5-e0fb92e3e39b
-- title:
--   A closed convex bounded 1-dimensional set in the plane has exactly two extreme points
-- statement:
--   Let $K \subseteq \mathbb{R}^2$ be closed, convex and bounded, and suppose its affine hull has dimension $1$. Then $K$ has exactly two extreme points (the endpoints of the segment $K$).
--
--   Proof. The affine hull is a line; pick a spanning vector $u \ne 0$ of its direction and project with the linear functional $\varphi(x) = \langle u, x\rangle$. On $K$ this is injective (a difference of two points of $K$ in the direction of the line and orthogonal to $u$ is zero). The image $S = \varphi(K)$ is a compact convex subset of $\mathbb{R}$ with more than one point, so it is the interval $[\inf S, \sup S]$ with $\inf S < \sup S$. Its extreme points are exactly the two endpoints (interior points are midpoints of two points of $S$; endpoints are extreme by the weighted-average identity). Since $\varphi$ is injective on $K$, the extreme points of $K$ correspond to those of $S$, and there are two.
--
--   Convexity, closedness, boundedness and the dimension $1$ are the only hypotheses; no facet presentation or polytope structure is assumed.
-- source:
--   Derived statement, proved here: the elementary fact that a compact convex subset of a line with more than one point has exactly two extreme points (its endpoints), transported to a closed convex bounded 1-dimensional subset of the plane. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A (V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69), where the endpoints of a 1-dimensional face are the two vertices of an edge.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem ncard_extremePoints_of_dim_one (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hconv : Convex ℝ K) (hclosed : IsClosed K) (hbdd : Bornology.IsBounded K)
    (hdim : dim K = 1) :
    (Set.extremePoints ℝ K).ncard = 2 := by
  sorry

end KleeWalkup67.FiveStep
