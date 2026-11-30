-- Prove2me | Theorems.hex_60.hex_1c.Thm_blockProj_isSymmetric
-- name    : blockProj_isSymmetric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:16:23.30835+00:00
-- url     : https://prove2.me/theorems/601c3bbd-61ce-563c-8369-8f22781d7e33
-- title:
--   block Proj is Symmetric: block Proj is Symmetric
-- statement:
--   The block Proj is Symmetric construction uses the block Proj is Symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4046-L4051
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4046-L4051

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

theorem blockProj_isSymmetric (v : ℝ) : (blockProj hT hn v).IsSymmetric := by sorry
