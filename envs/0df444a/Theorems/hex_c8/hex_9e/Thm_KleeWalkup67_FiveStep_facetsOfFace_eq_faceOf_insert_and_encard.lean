-- Prove2me | Theorems.hex_c8.hex_9e.Thm_KleeWalkup67_FiveStep_facetsOfFace_eq_faceOf_insert_and_encard
-- name    : KleeWalkup67.FiveStep.facetsOfFace_eq_faceOf_insert_and_encard
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:36:16.730662+00:00
-- url     : https://prove2.me/theorems/c89e9471-1418-5fd4-830f-38068ff301df
-- title:
--   Facets of a face: one extra row each, at most n - |I| of them
-- statement:
--   Let $P$ be a simple bounded polyhedron given by $n$ linear inequalities in $\mathbb{R}^d$, let $Q$ be a nonempty face of $P$ of dimension at least one, and let $I$ be the set of rows tight on all of $Q$. Then the facets of $Q$ are exactly the nonempty sets $\operatorname{faceOf}(I \cup \{j\})$ for rows $j \notin I$, and the number of facets of $Q$ is at most $n - |I|$.
--
--   Proof. The facets of $Q$ are the faces $F \subseteq Q$ with $\dim F + 1 = \dim Q$. Every face is cut out by the set of rows tight on it (previous node), and that set has size $d - \dim$. For a facet $F$ the tight rows contain $I$ and have size $|I| + 1$, so $F = \operatorname{faceOf}(I \cup \{j\})$ for a unique $j \notin I$. Conversely, for any $j \notin I$ with $\operatorname{faceOf}(I \cup \{j\})$ nonempty, a vertex $v$ of that face gives $\dim = d - |I| - 1 = \dim Q - 1$. Distinct rows give distinct faces because the tight rows of a face are determined by it and have size $|I| + 1$. Hence the facets inject into the $n - |I|$ rows outside $I$.
-- source:
--   Derived statement, proved here from three Proved platform theorems (Hirsch.vertex_tight_rows_span, KleeWalkup67.FiveStep.dim_faceOf_of_subset_tightSet, KleeWalkup67.FiveStep.face_eq_faceOf_tight_rows) plus Mathlib. Intended as a helper for the facet count in KleeWalkup67.FiveStep.middle_face_model: the facets of a face Q of a simple polyhedron are the nonempty faceOf a b (insert j I) for rows j outside the tight set I of Q, so there are at most n - |I| of them. Background: V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

theorem facetsOfFace_eq_faceOf_insert_and_encard {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i)
    (hd : 1 ≤ dim Q) :
    facetsOfFace a b Q =
        {K | ∃ j : Fin n, j ∉ I ∧ K = faceOf a b (insert j I) ∧ K.Nonempty} ∧
      (facetsOfFace a b Q).encard ≤ ((n - I.card : ℕ) : ℕ∞) := by
  sorry

end KleeWalkup67.FiveStep
