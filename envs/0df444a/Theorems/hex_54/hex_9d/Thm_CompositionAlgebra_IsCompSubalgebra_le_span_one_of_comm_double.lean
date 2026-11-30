-- Prove2me | Theorems.hex_54.hex_9d.Thm_CompositionAlgebra_IsCompSubalgebra_le_span_one_of_comm_double
-- name    : CompositionAlgebra.IsCompSubalgebra.le_span_one_of_comm_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:50.3252+00:00
-- url     : https://prove2.me/theorems/549d3d85-ea30-5337-9f39-efb1f9e215bf
-- title:
--   Is Comp Subalgebra: le span one of comm double
-- statement:
--   If the doubled algebra is commutative, `A` is the line through the unit.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L295-L310
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L295-L310

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
omit [FiniteDimensional ℝ C]

theorem CompositionAlgebra.IsCompSubalgebra.le_span_one_of_comm_double
    (h : ∀ x ∈ double A u, ∀ y ∈ double A u, x * y = y * x) :
    A ≤ Submodule.span ℝ {(1 : C)} := by sorry
