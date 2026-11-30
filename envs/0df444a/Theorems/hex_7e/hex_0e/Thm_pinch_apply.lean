-- Prove2me | Theorems.hex_7e.hex_0e.Thm_pinch_apply
-- name    : pinch_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:26:50.313629+00:00
-- url     : https://prove2.me/theorems/7e0e2901-821b-49fa-9a89-9231ed97803a
-- title:
--   pinch apply: pinch apply
-- statement:
--   The pinch apply construction uses the pinch apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4057-L4060
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4057-L4060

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

theorem pinch_apply (D : F →ₗ[ℂ] F) (x : F) :
    pinch hT hn D x = ∑ v ∈ Finset.univ.image (hT.eigenvalues hn),
      blockProj hT hn v (D (blockProj hT hn v x)) := by sorry
