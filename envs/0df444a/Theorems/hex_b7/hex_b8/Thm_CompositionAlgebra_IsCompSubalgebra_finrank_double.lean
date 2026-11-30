-- Prove2me | Theorems.hex_b7.hex_b8.Thm_CompositionAlgebra_IsCompSubalgebra_finrank_double
-- name    : CompositionAlgebra.IsCompSubalgebra.finrank_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:58.317893+00:00
-- url     : https://prove2.me/theorems/b7b89aec-9430-4e52-91a5-2aefe5e09323
-- title:
--   Is Comp Subalgebra: finrank double
-- statement:
--   The doubling exactly doubles the dimension.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L255-L271
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L255-L271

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
omit [Nontrivial C]

theorem CompositionAlgebra.IsCompSubalgebra.finrank_double : Module.finrank ℝ (double A u) = 2 * Module.finrank ℝ A := by sorry
