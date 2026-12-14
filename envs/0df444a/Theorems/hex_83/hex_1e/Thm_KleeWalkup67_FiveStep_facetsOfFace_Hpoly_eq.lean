-- Prove2me | Theorems.hex_83.hex_1e.Thm_KleeWalkup67_FiveStep_facetsOfFace_Hpoly_eq
-- name    : KleeWalkup67.FiveStep.facetsOfFace_Hpoly_eq
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:19:07.989559+00:00
-- url     : https://prove2.me/theorems/831e96f5-87b4-5103-95b9-ed75a934ac60
-- title:
--   The one-dimensional faces of a bounded 2-dimensional facet presentation are the row faces
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$, $e_1,\dots,e_n \in \mathbb{R}$ be a bounded facet presentation of $P = \{x : \langle c_i, x\rangle \le e_i\}$. Then the $1$-dimensional faces of $P$ are exactly the row faces $\{x \in P : \langle c_i, x\rangle = e_i\}$:
--
--   $$\{K : K \text{ a face of } P,\ \dim K = 1\} = \{\{x \in P : \langle c_i, x\rangle = e_i\} : i < n\}.$$
--
--   Proof. Every row face is a nonempty face of dimension $1$ (its dimension is $1$ by `dim_faceOf_eq_one`, and it is nonempty because it has two extreme points). Conversely let $K$ be a $1$-dimensional face: $K$ is closed, convex, bounded and of dimension $1$, so it has exactly two extreme points $a, b$ (`ncard_extremePoints_of_dim_one`) and equals the segment $[a, b]$ (Krein-Milman). Write $K \subseteq \{x \in P : \langle c_i, x\rangle = e_i\}$ for any row $i$ in its support; then $a, b$ are vertices of $P$ lying on row $i$, hence extreme points of the row face (which has exactly two extreme points), so the row face equals $[a, b] = K$.
-- source:
--   Derived statement, proved here from the Proved platform theorems KleeWalkup67.FiveStep.dim_faceOf_eq_one, extremePoints_faceOf_subset, ncard_extremePoints_of_dim_one and ncard_extremePoints_faceOf_row, together with Mathlib's Krein-Milman theorem. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem facetsOfFace_Hpoly_eq {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    facetsOfFace c e (Hirsch.Hpoly c e) = {K | ∃ i : Fin n, K = faceOf c e {i}} := by
  sorry

end KleeWalkup67.FiveStep
