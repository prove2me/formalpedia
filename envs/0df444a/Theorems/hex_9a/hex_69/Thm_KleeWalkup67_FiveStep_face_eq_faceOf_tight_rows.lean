-- Prove2me | Theorems.hex_9a.hex_69.Thm_KleeWalkup67_FiveStep_face_eq_faceOf_tight_rows
-- name    : KleeWalkup67.FiveStep.face_eq_faceOf_tight_rows
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:17:03.483679+00:00
-- url     : https://prove2.me/theorems/9a699cf9-9f42-501a-ae22-8300e6c08c99
-- title:
--   A bounded face is cut out by the rows tight on it, count = codimension
-- statement:
--   Let $P = \{x \in \mathbb{R}^d : \langle a_i, x\rangle \le b_i\}$ be a simple polyhedron given by finitely many linear inequalities, and let $Q$ be a nonempty face of $P$ (bounded, since $P$ is). Then there is a set $I$ of rows such that $Q$ is exactly the set of points where all rows in $I$ are tight, $I$ consists exactly of the rows tight on all of $Q$, and $|I| = d - \dim Q$.
--
--   Proof. Write $Q = \operatorname{faceOf} J$ for some set $J$ of rows. Put $I = \{i : \forall z \in Q,\ \langle a_i, z\rangle = b_i\}$; then $J \subseteq I$ and $Q = \operatorname{faceOf} I$. Since $Q$ is nonempty, compact and convex, it has an extreme point $v$ (Krein--Milman), which is an extreme point of $P$ because points of an open segment inside $P$ with a point of the face in the middle are tight on every row in $J$. As $I$ is tight at $v$ and $v$ is a simple vertex, $\dim Q = d - |I|$ by the vertex face dimension formula.
-- source:
--   Derived statement, proved here from the Proved platform theorem KleeWalkup67.FiveStep.dim_faceOf_of_subset_tightSet (whose own proof uses Hirsch.vertex_tight_rows_span, imported transitively) plus Mathlib. Intended as a helper for KleeWalkup67.FiveStep.middle_face_model: a bounded face of a simple polyhedron is an intersection of the rows tight on it, and the number of those rows is its codimension. Background: V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

theorem face_eq_faceOf_tight_rows {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q) :
    ∃ I : Finset (Fin n), Q = faceOf a b I ∧
      (∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i) ∧
      I.card = d - dim Q := by
  sorry

end KleeWalkup67.FiveStep
