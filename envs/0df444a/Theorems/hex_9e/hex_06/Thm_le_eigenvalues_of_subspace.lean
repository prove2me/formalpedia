-- Prove2me | Theorems.hex_9e.hex_06.Thm_le_eigenvalues_of_subspace
-- name    : le_eigenvalues_of_subspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:24:42.898872+00:00
-- url     : https://prove2.me/theorems/9e06086b-6b1b-5ce2-8292-3182d06d15b9
-- title:
--   le eigenvalues of subspace: le eigenvalues of subspace
-- statement:
--   **Courant–Fischer, lower half.** If `re ⟪x, T x⟫ ≥ c ‖x‖²` on a subspace of dimension
--   `> k`, then `c ≤ ν_k`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3808-L3835
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3808-L3835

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

theorem le_eigenvalues_of_subspace (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n)
    (S : Submodule ℂ F) (hS : k.1 < finrank ℂ S) (c : ℝ)
    (h : ∀ x ∈ S, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) : c ≤ hT.eigenvalues hn k := by sorry
