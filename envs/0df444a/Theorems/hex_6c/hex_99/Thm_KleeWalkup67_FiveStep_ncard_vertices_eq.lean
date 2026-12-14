-- Prove2me | Theorems.hex_6c.hex_99.Thm_KleeWalkup67_FiveStep_ncard_vertices_eq
-- name    : KleeWalkup67.FiveStep.ncard_vertices_eq
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:31:37.650222+00:00
-- url     : https://prove2.me/theorems/6c994c98-c6cd-5771-9479-e2962bf08641
-- title:
--   A simple bounded 2-dimensional facet presentation has as many vertices as rows
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$, $e_1,\dots,e_n \in \mathbb{R}$ be a simple bounded facet presentation of $P = \{x : \langle c_i, x\rangle \le e_i\}$. Then $P$ has exactly $n$ vertices, i.e. $\mathrm{extremePoints}\,P$ has $n$ elements.
--
--   Proof. A vertex is determined by its two tight rows (`tightSet_injOn_vertices`), so the vertex set is finite once embedded into pairs of rows. Each vertex has exactly $2$ tight rows (simplicity), and each row contains exactly $2$ vertices (`ncard_extremePoints_faceOf_row`). Double counting the vertex-row incidence set gives $2|V| = 2n$, hence $|V| = n$.
-- source:
--   Derived statement, reduction over the Proved platform theorems KleeWalkup67.FiveStep.tightSet_injOn_vertices, KleeWalkup67.FiveStep.ncard_extremePoints_faceOf_row and KleeWalkup67.FiveStep.extremePoints_faceOf_subset. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69: it counts the vertices of a simple 2-dimensional polygon, a step used when checking the definition of property A.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem ncard_vertices_eq {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e) (hs : IsSimple c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    (Set.extremePoints ℝ (Hirsch.Hpoly c e)).ncard = n := by
  sorry

end KleeWalkup67.FiveStep
