-- Prove2me | Theorems.hex_92.hex_d4.Thm_CompositionAlgebra_realCompEmb_apply
-- name    : CompositionAlgebra.realCompEmb_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:23:12.891041+00:00
-- url     : https://prove2.me/theorems/92d41a2a-e327-5938-8f92-70205524cbee
-- title:
--   Composition Algebra: real Comp Emb apply
-- statement:
--   The Composition Algebra construction uses the real Comp Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L307-L308
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L307-L308

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.realCompEmb_apply (x : ℝ) :
    (realCompEmb (C := C)).toLinearMap x = x • (1 : C) := by sorry

attribute [defeq] CompositionAlgebra.realCompEmb_apply
