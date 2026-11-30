-- Prove2me | Theorems.hex_9a.hex_81.Thm_quad_lower
-- name    : quad_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:18:19.799176+00:00
-- url     : https://prove2.me/theorems/9a81c898-3e78-5925-bd1a-15a66f77088c
-- title:
--   quad lower: quad lower
-- statement:
--   The lower quadratic estimate behind the first-order perturbation formula.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4308-L4384
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4308-L4384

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

theorem quad_lower {T₀ D R : F →L[ℂ] F} (hT₀ : (T₀ : F →ₗ[ℂ] F).IsSymmetric)
    (u : OrthonormalBasis (Fin n) ℂ F) (ν : Fin n → ℝ) (hu1 : ∀ j, T₀ (u j) = (ν j : ℂ) • u j)
    (Z : Finset (Fin n)) {νk dk g h δ : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (hR : ‖R‖ ≤ δ * h)
    (hZν : ∀ j ∈ Z, ν j = νk) (hZoff : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ⟪u i, D (u j)⟫_ℂ = 0)
    (hZd : ∀ j ∈ Z, dk ≤ RCLike.re ⟪u j, D (u j)⟫_ℂ) (x : F)
    (hx : ∀ j ∉ Z, ⟪u j, x⟫_ℂ ≠ 0 → νk + g ≤ ν j) :
    (νk + h * dk - δ * h - h ^ 2 * (|dk| + 3 * ‖D‖) ^ 2 / (4 * g)) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪x, (T₀ + (h : ℂ) • D + R) x⟫_ℂ := by sorry
