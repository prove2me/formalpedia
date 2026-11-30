-- Prove2me | Theorems.hex_75.hex_40.Thm_exists_adapted_eigenbasis
-- name    : exists_adapted_eigenbasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:51.715144+00:00
-- url     : https://prove2.me/theorems/75402a7c-2c8f-5685-8980-c8520558a059
-- title:
--   exists adapted eigenbasis: exists adapted eigenbasis
-- statement:
--   **Adapted eigenbasis.** An orthonormal eigenbasis of `T₀`, sorted like its eigenvalues, which
--   diagonalizes the compression of `D` to every eigenspace, with decreasing diagonal entries.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4088-L4236
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4088-L4236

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
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)

theorem exists_adapted_eigenbasis {D : F →ₗ[ℂ] F} (hD : D.IsSymmetric) :
    ∃ u : OrthonormalBasis (Fin n) ℂ F,
      (∀ k, T₀ (u k) = (hT.eigenvalues hn k : ℂ) • u k) ∧
      (∀ j k, hT.eigenvalues hn j = hT.eigenvalues hn k → j ≠ k → ⟪u j, D (u k)⟫_ℂ = 0) ∧
      (∀ j k, hT.eigenvalues hn j = hT.eigenvalues hn k → j ≤ k →
        RCLike.re ⟪u k, D (u k)⟫_ℂ ≤ RCLike.re ⟪u j, D (u j)⟫_ℂ) := by sorry
