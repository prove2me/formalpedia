-- Prove2me | Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
-- name    : CompositionAlgebra.ip_sub_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:29.243456+00:00
-- url     : https://prove2.me/theorems/9ac581a8-06fe-579b-8da9-0afa872e9b06
-- title:
--   Composition Algebra: ip sub right
-- statement:
--   The Composition Algebra construction uses the ip sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L94-L94
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L94-L94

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

theorem CompositionAlgebra.ip_sub_right (x y z : C) : ip x (y - z) = ip x y - ip x z := by sorry
