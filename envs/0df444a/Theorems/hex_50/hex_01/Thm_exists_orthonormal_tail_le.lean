-- Prove2me | Theorems.hex_50.hex_01.Thm_exists_orthonormal_tail_le
-- name    : exists_orthonormal_tail_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:22.45378+00:00
-- url     : https://prove2.me/theorems/500127b2-1435-5633-8b80-7166cee29cc4
-- title:
--   exists orthonormal tail le: exists orthonormal tail le
-- statement:
--   A positive trace-class operator has small quadratic form off a suitable finite orthonormal
--   family.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3018-L3064
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3018-L3064

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem exists_orthonormal_tail_le {A : E →L[ℂ] E} (hA : IsPosTraceClass A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → E), Orthonormal ℂ v ∧
      ∀ y, (∀ i, ⟪v i, y⟫_ℂ = 0) → RCLike.re ⟪y, A y⟫_ℂ ≤ ε * ‖y‖ ^ 2 := by sorry
