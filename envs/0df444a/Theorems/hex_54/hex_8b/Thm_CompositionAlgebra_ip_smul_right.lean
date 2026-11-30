-- Prove2me | Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
-- name    : CompositionAlgebra.ip_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:32:38.298228+00:00
-- url     : https://prove2.me/theorems/548b4489-cf2e-500f-be97-369f6b830676
-- title:
--   Composition Algebra: ip smul right
-- statement:
--   The Composition Algebra construction uses the ip smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L96-L96
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L96-L96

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

theorem CompositionAlgebra.ip_smul_right (r : ℝ) (x y : C) : ip x (r • y) = r * ip x y := by sorry
