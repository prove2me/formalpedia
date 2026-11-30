-- Prove2me | Theorems.hex_81.hex_4a.Thm_isUnit_one_sub_smul_of_injective
-- name    : isUnit_one_sub_smul_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:25:35.140656+00:00
-- url     : https://prove2.me/theorems/814ac2d8-7c9f-5d3f-9d37-39282d545c84
-- title:
--   is Unit one sub smul of injective: is Unit one sub smul of injective
-- statement:
--   The is Unit one sub smul of injective construction uses the is Unit one sub smul of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5510-L5525
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5510-L5525

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem isUnit_one_sub_smul_of_injective (U : F →L[ℂ] F) (β : ℝ)
    (h : ∀ y, y ≠ 0 → (U - exp (β * I) • 1) y ≠ 0) : IsUnit (1 - exp (-(β * I)) • U) := by sorry
