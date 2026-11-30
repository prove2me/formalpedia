-- Prove2me | Theorems.hex_75.hex_b8.Thm_orthonormal_star_comp
-- name    : orthonormal_star_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:52:31.843335+00:00
-- url     : https://prove2.me/theorems/75b8f289-99f5-5bba-abfe-6f55a53dca4b
-- title:
--   orthonormal star comp: orthonormal star comp
-- statement:
--   The orthonormal star comp construction uses the orthonormal star comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L896-L902
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L896-L902

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem orthonormal_star_comp {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) {n : ℕ}
    {v : Fin n → E} (hv : Orthonormal ℂ v) : Orthonormal ℂ (fun i => star M (v i)) := by sorry
