-- Prove2me | Theorems.hex_d6.hex_7f.Thm_CompositionAlgebra_jmul_hermOne_right
-- name    : CompositionAlgebra.jmul_hermOne_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:17.161971+00:00
-- url     : https://prove2.me/theorems/d67fcaf7-b826-4617-81b5-734d2229101f
-- title:
--   Composition Algebra: jmul herm One right
-- statement:
--   The Composition Algebra construction uses the jmul herm One right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L268-L269
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L268-L269

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.jmul_hermOne_right (A : HermMat ι C) : jmul A hermOne = A := by sorry
