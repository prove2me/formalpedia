-- Prove2me | Theorems.hex_b4.hex_2e.Thm_CompositionAlgebra_mulRight_injective
-- name    : CompositionAlgebra.mulRight_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:48.136631+00:00
-- url     : https://prove2.me/theorems/b42e2f2d-bbbe-5e56-8ca2-2e6239c7370f
-- title:
--   Composition Algebra: mul Right injective
-- statement:
--   Right multiplication by a unit vector is injective: it is a linear isometry of the norm
--   form.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L91-L101
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L91-L101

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
omit [Nontrivial C]

theorem CompositionAlgebra.mulRight_injective {u : C} (hnu : nf u = 1) :
    Function.Injective (mulRightL u : C →ₗ[ℝ] C) := by sorry
