-- Prove2me | Theorems.hex_bd.hex_05.Thm_CompositionAlgebra_isCompSubalgebra_spanOne
-- name    : CompositionAlgebra.isCompSubalgebra_spanOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:56.060302+00:00
-- url     : https://prove2.me/theorems/bd059548-1604-59d6-90bb-c63c46321290
-- title:
--   Composition Algebra: is Comp Subalgebra span One
-- statement:
--   The line through the unit is a composition subalgebra.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L318-L330
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L318-L330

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
omit [FiniteDimensional ℝ C]

theorem CompositionAlgebra.isCompSubalgebra_spanOne : IsCompSubalgebra (Submodule.span ℝ {(1 : C)}) := by sorry
