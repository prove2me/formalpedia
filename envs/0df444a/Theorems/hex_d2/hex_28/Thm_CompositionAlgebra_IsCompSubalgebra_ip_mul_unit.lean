-- Prove2me | Theorems.hex_d2.hex_28.Thm_CompositionAlgebra_IsCompSubalgebra_ip_mul_unit
-- name    : CompositionAlgebra.IsCompSubalgebra.ip_mul_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:31.229348+00:00
-- url     : https://prove2.me/theorems/d2285028-8b2b-4229-a846-13195ece3953
-- title:
--   Is Comp Subalgebra: ip mul unit
-- statement:
--   `A ⊥ A u`: the doubled part is orthogonal to the original. This is what makes the sum
--   `A ⊕ A u` direct.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L143-L145
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L143-L145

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

theorem CompositionAlgebra.IsCompSubalgebra.ip_mul_unit {a : C} (ha : a ∈ A) {b : C} (hb : b ∈ A) : ip (a * u) b = 0 := by sorry
