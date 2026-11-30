-- Prove2me | Theorems.hex_ae.hex_10.Thm_eigenvalues_mul_le_of_coord
-- name    : eigenvalues_mul_le_of_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:15.86069+00:00
-- url     : https://prove2.me/theorems/ae10a5a5-2daa-57f4-9ac3-e1fd0b50f3b0
-- title:
--   eigenvalues mul le of coord: eigenvalues mul le of coord
-- statement:
--   On the span of the top `k + 1` eigenvectors the quadratic form is `≥ ν_k`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3897-L3906
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3897-L3906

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
variable {n : ℕ} {T : F →ₗ[ℂ] F}

theorem eigenvalues_mul_le_of_coord (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n)
    (x : F) (hx : ∀ j : Fin n, k < j → ⟪hT.eigenvectorBasis hn j, x⟫_ℂ = 0) :
    hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by sorry
