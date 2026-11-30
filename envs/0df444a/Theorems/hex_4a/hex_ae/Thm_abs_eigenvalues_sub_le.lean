-- Prove2me | Theorems.hex_4a.hex_ae.Thm_abs_eigenvalues_sub_le
-- name    : abs_eigenvalues_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:23.814271+00:00
-- url     : https://prove2.me/theorems/4aae290c-797b-549b-940b-a40d3736002e
-- title:
--   abs eigenvalues sub le: abs eigenvalues sub le
-- statement:
--   Weyl's inequality, two-sided form.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3958-L3964
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3958-L3964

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

theorem abs_eigenvalues_sub_le {S T : F →L[ℂ] F} (hS : (S : F →ₗ[ℂ] F).IsSymmetric)
    (hT : (T : F →ₗ[ℂ] F).IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n) :
    |hS.eigenvalues hn k - hT.eigenvalues hn k| ≤ ‖S - T‖ := by sorry
