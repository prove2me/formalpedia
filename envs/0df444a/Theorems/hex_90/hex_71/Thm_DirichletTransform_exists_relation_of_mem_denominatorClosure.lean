-- Prove2me | Theorems.hex_90.hex_71.Thm_DirichletTransform_exists_relation_of_mem_denominatorClosure
-- name    : DirichletTransform.exists_relation_of_mem_denominatorClosure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:16:39.369043+00:00
-- url     : https://prove2.me/theorems/9071e720-2106-53d4-9f1f-97a823a674b4
-- title:
--   Dirichlet Transform: exists relation of mem denominator Closure
-- statement:
--   Clearing denominators reduces dependence in a saturated finite span to dependence
--   of coefficient vectors over the original integral domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Associated/LinearDependence.lean#L48-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Associated/LinearDependence.lean#L48-L67

module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.FiniteType
public import Definitions.hex_2c.hex_1d.Def_Carlson_Associated_LinearDependence
set_option autoImplicit true
@[expose] public section
open scoped Classical
public section
noncomputable section
open DirichletTransform

theorem DirichletTransform.exists_relation_of_mem_denominatorClosure
    {A M J K : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
    [Fintype J] [Fintype K] (v : K → M) (w : J → M)
    (hcard : Fintype.card K < Fintype.card J)
    (hw : ∀ j, w j ∈ denominatorClosure (Submodule.span A (Set.range v))) :
    ∃ a : J → A, (∃ j, a j ≠ 0) ∧ ∑ j, a j • w j = 0 := by sorry
