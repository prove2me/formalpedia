-- Prove2me | Theorems.hex_80.hex_89.Thm_norm_sub_smul_apply_sq
-- name    : norm_sub_smul_apply_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:48.773214+00:00
-- url     : https://prove2.me/theorems/8089cb17-624f-58fc-b3ea-5480076ec0ba
-- title:
--   norm sub smul apply sq: norm sub smul apply sq
-- statement:
--   Zeroth-order decomposition: for `x₀ ∈ K`, `x₁ ∈ Kᗮ`,
--   `‖(U - z)(x₀ + x₁)‖² = ‖e - z‖² ‖x₀‖² + ‖(U - z) x₁‖²`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3473-L3486
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3473-L3486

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

theorem norm_sub_smul_apply_sq {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) {e : ℂ}
    (he : ‖e‖ = 1) {K : Submodule ℂ E} (heig : ∀ k ∈ K, U k = e • k) (z : ℂ) {x₀ x₁ : E}
    (h₀ : x₀ ∈ K) (h₁ : x₁ ∈ Kᗮ) :
    ‖(U - z • 1) (x₀ + x₁)‖ ^ 2 = ‖e - z‖ ^ 2 * ‖x₀‖ ^ 2 + ‖(U - z • 1) x₁‖ ^ 2 := by sorry
