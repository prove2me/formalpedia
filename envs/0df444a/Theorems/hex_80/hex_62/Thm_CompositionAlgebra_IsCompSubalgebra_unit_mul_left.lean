-- Prove2me | Theorems.hex_80.hex_62.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_left
-- name    : CompositionAlgebra.IsCompSubalgebra.unit_mul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:57:06.686943+00:00
-- url     : https://prove2.me/theorems/8062c094-bc68-458a-af20-385639517727
-- title:
--   Is Comp Subalgebra: unit mul left
-- statement:
--   `u (a* y) = a (u y)` for `a ∈ A`: moving `A` across the doubling vector on the left.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L162-L168
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L162-L168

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

theorem CompositionAlgebra.IsCompSubalgebra.unit_mul_left {a : C} (ha : a ∈ A) (y : C) :
    u * (cstar a * y) = a * (u * y) := by sorry
