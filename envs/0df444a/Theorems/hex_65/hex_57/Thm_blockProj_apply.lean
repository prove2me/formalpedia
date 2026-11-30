-- Prove2me | Theorems.hex_65.hex_57.Thm_blockProj_apply
-- name    : blockProj_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:33.034567+00:00
-- url     : https://prove2.me/theorems/6557f16f-a06e-5b8b-9bf7-6a4ca517f9b2
-- title:
--   block Proj apply: block Proj apply
-- statement:
--   The block Proj apply construction uses the block Proj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4030-L4036
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4030-L4036

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)

theorem blockProj_apply (v : ℝ) (x : F) :
    blockProj hT hn v (T₀ x) = (v : ℂ) • blockProj hT hn v x := by sorry
