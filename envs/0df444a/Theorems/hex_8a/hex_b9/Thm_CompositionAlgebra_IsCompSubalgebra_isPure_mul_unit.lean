-- Prove2me | Theorems.hex_8a.hex_b9.Thm_CompositionAlgebra_IsCompSubalgebra_isPure_mul_unit
-- name    : CompositionAlgebra.IsCompSubalgebra.isPure_mul_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:46.680886+00:00
-- url     : https://prove2.me/theorems/8ab93510-7d86-5cfb-ad5e-bf514cc91799
-- title:
--   Is Comp Subalgebra: is Pure mul unit
-- statement:
--   Every element of `A u` is imaginary.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L149-L150
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L149-L150

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu
omit [Nontrivial C]

theorem CompositionAlgebra.IsCompSubalgebra.isPure_mul_unit {a : C} (ha : a ∈ A) : IsPure (a * u) := by sorry
