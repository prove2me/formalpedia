-- Prove2me | Theorems.hex_99.hex_1a.Thm_norm_ge_of_first_order
-- name    : norm_ge_of_first_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:08.914325+00:00
-- url     : https://prove2.me/theorems/991a0ddd-f49d-55e5-a871-95383efda4e0
-- title:
--   norm ge of first order: norm ge of first order
-- statement:
--   First-order lower bound near a crossing (combining `first_order_bound` with the gap).
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5654-L5710
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5654-L5710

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

theorem norm_ge_of_first_order {W U₀ L₀ : E →L[ℂ] E} (hU : U₀ ∈ unitary (E →L[ℂ] E))
    {e u : ℂ} (he : ‖e‖ = 1) (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (heig : ∀ k ∈ K, U₀ k = e • k) {σ h ρ lam Λ g : ℝ} (hσ : σ ^ 2 = 1) (hu : σ * u.im ≤ 0)
    (hR : ‖W - U₀ - ((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀))‖ ≤ h * ρ)
    (hpos : ∀ k ∈ K, lam * ‖k‖ ^ 2 ≤ RCLike.re ⟪k, L₀ k⟫_ℂ) (hΛ : ‖L₀‖ ≤ Λ) (hh : 0 ≤ h)
    (hg : 0 < g) (hlam : 0 < lam) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ lam / 4)
    (hhs : h * (lam + Λ) * (Λ + ρ) ≤ g * lam / 4)
    (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ≤ ‖(U₀ - (e * u) • 1) x‖) (x : E) :
    h * g * lam / (2 * (g + h * (lam + Λ))) * ‖x‖ ≤ ‖(W - (e * u) • 1) x‖ := by sorry
