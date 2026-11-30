-- Prove2me | Theorems.hex_d2.hex_89.Thm_CompositionAlgebra_mul_add_mul
-- name    : CompositionAlgebra.mul_add_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:32.05745+00:00
-- url     : https://prove2.me/theorems/d28953d0-55ac-4f71-932b-755957f1fa34
-- title:
--   Composition Algebra: mul add mul
-- statement:
--   The polarised quadratic relation:
--   `x y + y x = 2⟪x,1⟫ • y + 2⟪y,1⟫ • x - 2⟪x,y⟫ • 1`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L288-L293
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L288-L293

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

theorem CompositionAlgebra.mul_add_mul (x y : C) :
    x * y + y * x = (2 * ip x 1) • y + (2 * ip y 1) • x - (2 * ip x y) • (1 : C) := by sorry
