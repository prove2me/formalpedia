-- Prove2me | Theorems.hex_53.hex_c7.Thm_CompositionAlgebra_nf_sub
-- name    : CompositionAlgebra.nf_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:26:38.023427+00:00
-- url     : https://prove2.me/theorems/53c7248b-1653-4f79-8b33-2c6106b6bd89
-- title:
--   Composition Algebra: nf sub
-- statement:
--   The Composition Algebra construction uses the nf sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L127-L129
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L127-L129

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

theorem CompositionAlgebra.nf_sub (x y : C) : nf (x - y) = nf x - 2 * ip x y + nf y := by sorry
