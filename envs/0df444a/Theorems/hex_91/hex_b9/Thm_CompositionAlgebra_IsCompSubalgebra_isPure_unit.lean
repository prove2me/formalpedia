-- Prove2me | Theorems.hex_91.hex_b9.Thm_CompositionAlgebra_IsCompSubalgebra_isPure_unit
-- name    : CompositionAlgebra.IsCompSubalgebra.isPure_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:07:52.129017+00:00
-- url     : https://prove2.me/theorems/91b979f9-e6e0-4ea8-9469-eed219fae8a7
-- title:
--   Is Comp Subalgebra: is Pure unit
-- statement:
--   The doubling vector is imaginary: it is orthogonal to `1 ∈ A`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L125-L127
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L125-L127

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
omit [Nontrivial C]

theorem CompositionAlgebra.IsCompSubalgebra.isPure_unit : IsPure u := by sorry
