-- Prove2me | Theorems.hex_8f.hex_a4.Thm_im_inner_apply_eq_sum
-- name    : im_inner_apply_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:07.499743+00:00
-- url     : https://prove2.me/theorems/8fa49c00-6fef-5d88-954a-854bcd432b7e
-- title:
--   im inner apply eq sum: im inner apply eq sum
-- statement:
--   `Im ⟨y, W y⟩` in an eigenbasis of `W`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6419-L6439
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6419-L6439

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [FiniteDimensional ℂ F]

theorem im_inner_apply_eq_sum {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ F) (W : F →L[ℂ] F)
    (lam : Fin n → ℝ) (he : ∀ k, W (e k) = exp (lam k * I) • e k) (y : F) :
    (⟪y, W y⟫_ℂ).im = ∑ k, Real.sin (lam k) * ‖⟪e k, y⟫_ℂ‖ ^ 2 := by sorry
