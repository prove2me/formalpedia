-- Prove2me | Theorems.hex_cb.hex_16.Thm_KleeWalkup67_FiveStep_encard_facetsOfFace
-- name    : KleeWalkup67.FiveStep.encard_facetsOfFace
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:03:50.615473+00:00
-- url     : https://prove2.me/theorems/cb162cd0-d739-5734-8be3-50399fd47177
-- title:
--   The number of facets of a bounded 2-dimensional facet presentation is the number of rows
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$, $e_1,\dots,e_n \in \mathbb{R}$ be a bounded facet presentation of $P = \{x : \langle c_i, x\rangle \le e_i\}$. Then $P$ has exactly $n$ facets: the facet set $\mathrm{facetsOfFace}\,c\,e\,P$ has cardinality $n$.
--
--   Proof. The facets of $P$ are exactly the row faces (`facetsOfFace_Hpoly_eq`), and distinct rows define distinct row faces (`faceOf_singleton_injective`). Hence the facets are the range of an injective map on the $n$-element set of rows, which has cardinality $n$.
-- source:
--   Derived statement, reduction over the Proved platform theorems KleeWalkup67.FiveStep.facetsOfFace_Hpoly_eq and KleeWalkup67.FiveStep.faceOf_singleton_injective. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69: a facet-counting step used when checking the facet-count condition in the definition of property A.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem encard_facetsOfFace {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    (facetsOfFace c e (Hirsch.Hpoly c e)).encard = n := by
  sorry

end KleeWalkup67.FiveStep
