-- Prove2me | Theorems.hex_4f.hex_05.Thm_CompositionAlgebra_IsCompSubalgebra_forced_assoc
-- name    : CompositionAlgebra.IsCompSubalgebra.forced_assoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:33.312371+00:00
-- url     : https://prove2.me/theorems/4f059d7f-6693-5697-a816-d881cd660634
-- title:
--   Is Comp Subalgebra: forced assoc
-- statement:
--   **Forced associativity.** If some unit vector is orthogonal to the composition subalgebra
--   `A`, then `A` is associative.
--
--   This is where Hurwitz's dimension bound actually comes from. The hypothesis is the *existence*
--   of `u`, and the conclusion is a property of `A` alone: the norm form of `C`, restricted to
--   `A ⊕ A u`, is multiplicative for free, and multiplicativity there is equivalent to
--   associativity of `A`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L213-L249
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L213-L249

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

theorem CompositionAlgebra.IsCompSubalgebra.forced_assoc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, (x * y) * z = x * (y * z) := by sorry
