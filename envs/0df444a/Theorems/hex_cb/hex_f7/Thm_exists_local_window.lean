-- Prove2me | Theorems.hex_cb.hex_f7.Thm_exists_local_window
-- name    : exists_local_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:18.178127+00:00
-- url     : https://prove2.me/theorems/cbf73385-69ce-514f-b0ca-f7be5d44cc00
-- title:
--   exists local window: exists local window
-- statement:
--   **Local spectral window at a crossing.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5713-L5843
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5713-L5843

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_local_window {U : ℝ → E →L[ℂ] E} {t₀ : ℝ} {L₀ : E →L[ℂ] E} {α : ℝ}
    (hd : HasDerivAt U (I • (U t₀ * L₀)) t₀) (hU₀ : U t₀ ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((U t₀ - 1 : E →L[ℂ] E) : E → E)) (hα : exp (α * I) ≠ 1)
    (hL : ∀ v : E, v ≠ 0 → 0 < RCLike.re ⟪v, L₀ v⟫_ℂ)
    (K₀ : Submodule ℂ E) [FiniteDimensional ℂ K₀]
    (hK₀ : ∀ v, v ∈ K₀ ↔ (U t₀ - exp (α * I) • 1) v = 0) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ h > 0, h ≤ h₀ ∧ ∃ c > 0,
      (∀ t ∈ Icc (t₀ - h) (t₀ + h), ∀ x, c * ‖x‖ ≤ ‖(U t - exp ((α + δ : ℝ) * I) • 1) x‖) ∧
      (∀ θ ∈ Icc α (α + δ), ∀ x, c * ‖x‖ ≤ ‖(U (t₀ - h) - exp ((θ : ℂ) * I) • 1) x‖) ∧
      (∀ θ ∈ Icc (α - δ) α, ∀ x, c * ‖x‖ ≤ ‖(U (t₀ + h) - exp ((θ : ℂ) * I) • 1) x‖) := by sorry
