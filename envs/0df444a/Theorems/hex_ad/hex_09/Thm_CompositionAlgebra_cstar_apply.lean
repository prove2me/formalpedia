-- Prove2me | Theorems.hex_ad.hex_09.Thm_CompositionAlgebra_cstar_apply
-- name    : CompositionAlgebra.cstar_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:57:10.591886+00:00
-- url     : https://prove2.me/theorems/ad09c291-c1f6-4e17-8317-d41cd88c9caa
-- title:
--   Composition Algebra: cstar apply
-- statement:
--   The Composition Algebra construction uses the cstar apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L176-L176
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L176-L176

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

theorem CompositionAlgebra.cstar_apply (x : C) : cstar x = (2 * ip x 1) • (1 : C) - x := by sorry
