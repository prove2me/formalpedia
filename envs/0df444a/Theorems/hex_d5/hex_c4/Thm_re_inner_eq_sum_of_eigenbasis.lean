-- Prove2me | Theorems.hex_d5.hex_c4.Thm_re_inner_eq_sum_of_eigenbasis
-- name    : re_inner_eq_sum_of_eigenbasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:11.229655+00:00
-- url     : https://prove2.me/theorems/d5c4a346-a882-56d3-8540-b26ac1c3afa0
-- title:
--   re inner eq sum of eigenbasis: re inner eq sum of eigenbasis
-- statement:
--   The quadratic form in an orthonormal eigenbasis.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3790-L3802
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3790-L3802

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [FiniteDimensional ℂ F]

theorem re_inner_eq_sum_of_eigenbasis {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ F) (ν : ι → ℝ)
    (hb : ∀ i, T (b i) = (ν i : ℂ) • b i) (x : F) :
    RCLike.re ⟪x, T x⟫_ℂ = ∑ i, ν i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by sorry
