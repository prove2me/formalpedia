-- Prove2me | Theorems.hex_5c.hex_80.Thm_CompositionAlgebra_CompEmb_range_double
-- name    : CompositionAlgebra.CompEmb.range_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:23:34.403456+00:00
-- url     : https://prove2.me/theorems/5c807e23-53ad-5ddb-835c-5a17f7d6d69a
-- title:
--   Comp Emb: range double
-- statement:
--   The transported embedding lands exactly on the internal double of the range.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L277-L286
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L277-L286

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
open CompositionAlgebra.CompEmb
universe u v
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable {D : Type v} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]
variable (f : CompEmb D C) {u : C}
  (hu : ∀ a ∈ LinearMap.range f.toLinearMap, ip u a = 0) (hnu : nf u = 1)
include hu hnu

theorem CompositionAlgebra.CompEmb.range_double :
    LinearMap.range (f.double hu hnu).toLinearMap
      = _root_.CompositionAlgebra.double (LinearMap.range f.toLinearMap) u := by sorry
