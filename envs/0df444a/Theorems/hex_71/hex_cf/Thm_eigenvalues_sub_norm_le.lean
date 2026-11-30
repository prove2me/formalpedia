-- Prove2me | Theorems.hex_71.hex_cf.Thm_eigenvalues_sub_norm_le
-- name    : eigenvalues_sub_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:23.726578+00:00
-- url     : https://prove2.me/theorems/71cf0e7a-ffc0-5b1c-a5d4-e55f6c119b40
-- title:
--   eigenvalues sub norm le: eigenvalues sub norm le
-- statement:
--   **Weyl's inequality**: `ν_k(T) - ‖S - T‖ ≤ ν_k(S)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3935-L3955
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3935-L3955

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

theorem eigenvalues_sub_norm_le {S T : F →L[ℂ] F} (hS : (S : F →ₗ[ℂ] F).IsSymmetric)
    (hT : (T : F →ₗ[ℂ] F).IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n) :
    hT.eigenvalues hn k - ‖S - T‖ ≤ hS.eigenvalues hn k := by sorry
