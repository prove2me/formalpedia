-- Prove2me | Theorems.hex_ae.hex_59.Thm_CompositionAlgebra_herm_apply
-- name    : CompositionAlgebra.herm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:05.845279+00:00
-- url     : https://prove2.me/theorems/ae5971d1-e4f3-425e-a546-571f9adb4215
-- title:
--   Composition Algebra: herm apply
-- statement:
--   The Composition Algebra construction uses the herm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L162-L163
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L162-L163

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem CompositionAlgebra.herm_apply (A : HermMat ι C) (i j : ι) :
    (A : Matrix ι ι C) j i = cstar ((A : Matrix ι ι C) i j) := by sorry
