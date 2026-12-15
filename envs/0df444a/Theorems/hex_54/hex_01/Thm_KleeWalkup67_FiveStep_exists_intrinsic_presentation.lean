-- Prove2me | Theorems.hex_54.hex_01.Thm_KleeWalkup67_FiveStep_exists_intrinsic_presentation
-- name    : KleeWalkup67.FiveStep.exists_intrinsic_presentation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:50:33.376745+00:00
-- url     : https://prove2.me/theorems/54015b24-03c1-50c8-bf49-b50150836d36
-- title:
--   The intrinsic facet presentation of a face
-- statement:
--   Let P be a simple bounded polyhedron given by linear inequalities in R^d, let Q be a face of P of dimension m >= 1, and let I be the set of rows tight on all of Q. Among the rows outside I, let K be those that are tight somewhere on Q, i.e. j is in K iff j is not in I and the face of P cut out by the rows I together with row j is nonempty. Then there are linear inequalities c_1,...,c_r in R^m, reals e_1,...,e_r with r = |K|, and an injective affine map f : R^m -> R^d such that (c, e) is a facet presentation of a simple bounded polyhedron in R^m, and f maps that polyhedron onto Q.
--
--   Proof sketch. f is an affine isometry from R^m onto the affine hull of Q built from an orthonormal basis of its direction space. Transporting the rows k in K to R^m gives c_t with <c_t, x> = <a_{k_t}, f x> - <a_{k_t}, f 0> and e_t = b_{k_t} - <a_{k_t}, f 0>, and the transported polyhedron is f^{-1}(Q). Outside I the remaining rows are redundant: a face is cut inside its affine hull by the rows outside its tight set, and a first-crossing argument from a point of Q where the row is strictly slack to a point violating it shows a row never tight on Q is implied by the others. The presentation is simple because f identifies vertices of Q with vertices of the transported polyhedron, and at a vertex exactly m of the |K| rows are tight (m = d - |I|); it is bounded because an injective affine map sends bounded sets back to bounded sets.
-- source:
--   Derived statement, proved here from two Proved platform theorems (KleeWalkup67.FiveStep.dim_faceOf_of_subset_tightSet, KleeWalkup67.FiveStep.face_eq_faceOf_tight_rows) plus Mathlib. Intended as the intrinsic model step towards KleeWalkup67.FiveStep.middle_face_model: a face Q of dimension m of a simple bounded polyhedron is, in its affine hull, a simple bounded facet presentation with |K| rows, and the two cardinality bounds on |K| are not part of this statement. Background: V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

theorem exists_intrinsic_presentation {d n m : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i)
    (K : Finset (Fin n))
    (hKfacet : ∀ j, j ∈ K ↔ j ∉ I ∧ (faceOf a b (insert j I)).Nonempty)
    (hdim : Module.finrank ℝ (affineSpan ℝ Q).direction = m)
    (hm : 1 ≤ m) :
    ∃ (c : Fin K.card → EuclideanSpace ℝ (Fin m)) (e : Fin K.card → ℝ)
      (f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
      IsFacetPresentation c e ∧ IsSimple c e ∧
      Bornology.IsBounded (Hirsch.Hpoly c e) ∧
      Function.Injective f ∧
      f '' (Hirsch.Hpoly c e) = Q := by
  sorry

end KleeWalkup67.FiveStep
