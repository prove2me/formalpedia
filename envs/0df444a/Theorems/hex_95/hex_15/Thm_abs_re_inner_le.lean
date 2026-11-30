-- Prove2me | Theorems.hex_95.hex_15.Thm_abs_re_inner_le
-- name    : abs_re_inner_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:03.718631+00:00
-- url     : https://prove2.me/theorems/95152b5c-7f56-5185-887b-e967c33c4846
-- title:
--   abs re inner le: abs re inner le
-- statement:
--   The abs re inner le construction uses the abs re inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4268-L4273
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4268-L4273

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
variable {n : ℕ}
omit [FiniteDimensional ℂ F]

theorem abs_re_inner_le (D : F →L[ℂ] F) (a b : F) :
    |RCLike.re ⟪a, D b⟫_ℂ| ≤ ‖D‖ * ‖a‖ * ‖b‖ := by sorry
