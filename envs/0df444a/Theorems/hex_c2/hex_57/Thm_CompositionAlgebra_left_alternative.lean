-- Prove2me | Theorems.hex_c2.hex_57.Thm_CompositionAlgebra_left_alternative
-- name    : CompositionAlgebra.left_alternative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:55:48.895835+00:00
-- url     : https://prove2.me/theorems/c2574e09-b70b-51d8-b524-78b9335be22b
-- title:
--   Composition Algebra: left alternative
-- statement:
--   **Left alternativity**: `x (x y) = (x x) y`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L310-L316
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L310-L316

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

theorem CompositionAlgebra.left_alternative (x y : C) : x * (x * y) = (x * x) * y := by sorry
