-- Prove2me | Theorems.hex_62.hex_18.Thm_CompositionAlgebra_IsCompSubalgebra_unit_comm
-- name    : CompositionAlgebra.IsCompSubalgebra.unit_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:41.905561+00:00
-- url     : https://prove2.me/theorems/6218e42f-cd9e-41f1-b24b-79bf698398fc
-- title:
--   Is Comp Subalgebra: unit comm
-- statement:
--   `a u = u a*` for `a ∈ A`: the doubling vector conjugates `A`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L154-L159
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L154-L159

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

theorem CompositionAlgebra.IsCompSubalgebra.unit_comm {a : C} (ha : a ∈ A) : a * u = u * cstar a := by sorry
