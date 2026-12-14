-- Prove2me | Theorems.hex_69.hex_dc.Thm_KleeWalkup67_FiveStep_surroundedBy_Hpoly_eq
-- name    : KleeWalkup67.FiveStep.surroundedBy_Hpoly_eq
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:24:33.434103+00:00
-- url     : https://prove2.me/theorems/69dc6788-f4c4-5ddc-9522-f3f9dd6d55ad
-- title:
--   Surrounded vertices of a 2-dimensional facet presentation, in terms of tight rows
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$, $e_1,\dots,e_n \in \mathbb{R}$ be a bounded facet presentation of $P = \{x : \langle c_i, x\rangle \le e_i\}$ and let $\mathcal{X}$ be a set of facets. Then a point $v$ is surrounded by $\mathcal{X}$ (a vertex of $P$ all of whose incident facets lie in $\mathcal{X}$) iff $v$ is a vertex of $P$ and every row $i$ tight at $v$, $\langle c_i, v\rangle = e_i$, has its row face in $\mathcal{X}$:
--
--   $$\mathrm{surroundedBy}\,c\,e\,P\,\mathcal{X} = \{v \in \mathrm{ext}(P) : \forall i,\ \langle c_i, v\rangle = e_i \Rightarrow \{x \in P : \langle c_i, x\rangle = e_i\} \in \mathcal{X}\}.$$
--
--   Proof. The facets of $P$ are exactly the row faces (`facetsOfFace_Hpoly_eq`), a vertex lies in the row face of $i$ iff row $i$ is tight at it, so the two conditions coincide.
-- source:
--   Derived statement, reduction over the Proved platform theorem KleeWalkup67.FiveStep.facetsOfFace_Hpoly_eq (the 1-dimensional faces are the row faces). Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69: it turns the face-based definition of surroundedBy into a condition on the tight rows of a vertex.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem surroundedBy_Hpoly_eq {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    (X : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    surroundedBy c e (Hirsch.Hpoly c e) X
      = {v | v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) ∧
          ∀ i, i ∈ TightSet c e v → faceOf c e {i} ∈ X} := by
  sorry

end KleeWalkup67.FiveStep
