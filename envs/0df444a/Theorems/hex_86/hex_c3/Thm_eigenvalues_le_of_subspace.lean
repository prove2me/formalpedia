-- Prove2me | Theorems.hex_86.hex_c3.Thm_eigenvalues_le_of_subspace
-- name    : eigenvalues_le_of_subspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:12:58.741249+00:00
-- url     : https://prove2.me/theorems/86c34ea3-85a7-5617-b85a-da216c127932
-- title:
--   eigenvalues le of subspace: eigenvalues le of subspace
-- statement:
--   **Courant–Fischer, upper half.** If `re ⟪x, T x⟫ ≤ c ‖x‖²` on a subspace of dimension
--   `≥ n - k`, then `ν_k ≤ c`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3839-L3867
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3839-L3867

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

theorem eigenvalues_le_of_subspace (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n)
    (S : Submodule ℂ F) (hS : n - k.1 ≤ finrank ℂ S) (c : ℝ)
    (h : ∀ x ∈ S, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2) : hT.eigenvalues hn k ≤ c := by sorry
