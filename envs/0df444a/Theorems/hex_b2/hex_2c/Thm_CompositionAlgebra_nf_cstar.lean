-- Prove2me | Theorems.hex_b2.hex_2c.Thm_CompositionAlgebra_nf_cstar
-- name    : CompositionAlgebra.nf_cstar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:33.744248+00:00
-- url     : https://prove2.me/theorems/b22c85b7-5685-42a1-932d-bc381c075d08
-- title:
--   Composition Algebra: nf cstar
-- statement:
--   The Composition Algebra construction uses the nf cstar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L221-L224
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L221-L224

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

theorem CompositionAlgebra.nf_cstar [Nontrivial C] (x : C) : nf (cstar x) = nf x := by sorry
