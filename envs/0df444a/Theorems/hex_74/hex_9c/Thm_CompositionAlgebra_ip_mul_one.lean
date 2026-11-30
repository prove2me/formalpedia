-- Prove2me | Theorems.hex_74.hex_9c.Thm_CompositionAlgebra_ip_mul_one
-- name    : CompositionAlgebra.ip_mul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:55:30.393806+00:00
-- url     : https://prove2.me/theorems/749c1115-2d49-5930-9548-da9d22c0de05
-- title:
--   Composition Algebra: ip mul one
-- statement:
--   `⟪x y, 1⟫ = 2⟪x,1⟫⟪y,1⟫ - ⟪x,y⟫`: the real part of a product.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L254-L258
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L254-L258

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem CompositionAlgebra.ip_mul_one (x y : C) : ip (x * y) 1 = 2 * ip x 1 * ip y 1 - ip x y := by sorry
