-- Prove2me | Theorems.hex_89.hex_b8.Thm_CompositionAlgebra_comp
-- name    : CompositionAlgebra.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:57:55.530292+00:00
-- url     : https://prove2.me/theorems/89b8f125-6000-48c4-8992-138589534164
-- title:
--   Composition Algebra: comp
-- statement:
--   The **composition law**, in `nf` form.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L132-L132
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L132-L132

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

theorem CompositionAlgebra.comp (x y : C) : nf (x * y) = nf x * nf y := by sorry
