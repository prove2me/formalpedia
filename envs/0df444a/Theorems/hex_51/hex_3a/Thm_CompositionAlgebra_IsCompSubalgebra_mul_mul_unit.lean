-- Prove2me | Theorems.hex_51.hex_3a.Thm_CompositionAlgebra_IsCompSubalgebra_mul_mul_unit
-- name    : CompositionAlgebra.IsCompSubalgebra.mul_mul_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:07:57.070203+00:00
-- url     : https://prove2.me/theorems/513aa59b-439e-46c7-9e61-ac7403dc1476
-- title:
--   Is Comp Subalgebra: mul mul unit
-- statement:
--   **First Cayley–Dickson rule**: `a (b u) = (b a) u`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L171-L174
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L171-L174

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

theorem CompositionAlgebra.IsCompSubalgebra.mul_mul_unit {a : C} (ha : a ∈ A) {b : C} (hb : b ∈ A) :
    a * (b * u) = (b * a) * u := by sorry
