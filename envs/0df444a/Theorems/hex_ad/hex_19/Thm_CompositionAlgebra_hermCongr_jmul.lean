-- Prove2me | Theorems.hex_ad.hex_19.Thm_CompositionAlgebra_hermCongr_jmul
-- name    : CompositionAlgebra.hermCongr_jmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:33.282474+00:00
-- url     : https://prove2.me/theorems/ad196c9d-18e5-40ac-a914-3218408707a8
-- title:
--   Composition Algebra: herm Congr jmul
-- statement:
--   The Composition Algebra construction uses the herm Congr jmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L455-L460
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L455-L460

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type w} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
variable {ι : Type v} [Fintype ι]

theorem CompositionAlgebra.hermCongr_jmul {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f) (A B : HermMat ι C) :
    hermCongr (ι := ι) hf (jmul A B) = jmul (hermCongr hf A) (hermCongr hf B) := by sorry
