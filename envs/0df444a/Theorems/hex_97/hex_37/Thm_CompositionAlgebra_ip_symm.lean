-- Prove2me | Theorems.hex_97.hex_37.Thm_CompositionAlgebra_ip_symm
-- name    : CompositionAlgebra.ip_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:57:16.417727+00:00
-- url     : https://prove2.me/theorems/97374901-732b-4c47-8b46-b7289c29b98f
-- title:
--   Composition Algebra: ip symm
-- statement:
--   The Composition Algebra construction uses the ip symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L89-L89
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L89-L89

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

theorem CompositionAlgebra.ip_symm (x y : C) : ip x y = ip y x := by sorry
