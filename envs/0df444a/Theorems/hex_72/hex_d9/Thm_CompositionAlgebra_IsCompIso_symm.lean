-- Prove2me | Theorems.hex_72.hex_d9.Thm_CompositionAlgebra_IsCompIso_symm
-- name    : CompositionAlgebra.IsCompIso.symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:24:20.2228+00:00
-- url     : https://prove2.me/theorems/72d91841-8768-4bf7-9c2f-095687d285f1
-- title:
--   Is Comp Iso: symm
-- statement:
--   The inverse of an isomorphism of composition algebras is one.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L192-L200
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L192-L200

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
universe u v w
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type v} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]

theorem CompositionAlgebra.IsCompIso.symm {e : C ≃ₗ[ℝ] D} (h : IsCompIso e) : IsCompIso e.symm := by sorry
