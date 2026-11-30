-- Prove2me | Theorems.hex_75.hex_4b.Thm_CompositionAlgebra_nf_eq_zero_iff
-- name    : CompositionAlgebra.nf_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:17:49.712946+00:00
-- url     : https://prove2.me/theorems/754bf2cb-282f-44b6-b531-b86fe7719d9d
-- title:
--   Composition Algebra: nf eq zero iff
-- statement:
--   The Composition Algebra construction uses the nf eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L109-L114
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L109-L114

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

theorem CompositionAlgebra.nf_eq_zero_iff {x : C} : nf x = 0 ↔ x = 0 := by sorry
