-- Prove2me | Theorems.hex_86.hex_71.Thm_CompositionAlgebra_range_realCompEmb
-- name    : CompositionAlgebra.range_realCompEmb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:24:42.343065+00:00
-- url     : https://prove2.me/theorems/8671c465-bc11-4b50-8d28-ff18064e65a6
-- title:
--   Composition Algebra: range real Comp Emb
-- statement:
--   The range of the base embedding is the line through the unit, the `A₀` of the dimension
--   proof.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L312-L314
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L312-L314

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.range_realCompEmb :
    LinearMap.range (realCompEmb (C := C)).toLinearMap = Submodule.span ℝ {(1 : C)} := by sorry
