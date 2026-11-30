-- Prove2me | Theorems.hex_53.hex_f7.Thm_norm_ge_of_gap
-- name    : norm_ge_of_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:27:45.637979+00:00
-- url     : https://prove2.me/theorems/53f7c719-b753-5bc4-aaba-9eff3d142d4f
-- title:
--   norm ge of gap: norm ge of gap
-- statement:
--   Zeroth-order lower bound from a gap on `Kᗮ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5629-L5651
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5629-L5651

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

theorem norm_ge_of_gap {U₀ : E →L[ℂ] E} (hU : U₀ ∈ unitary (E →L[ℂ] E)) {e : ℂ} (he : ‖e‖ = 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (heig : ∀ k ∈ K, U₀ k = e • k) {z : ℂ}
    {g : ℝ} (hg : 0 ≤ g) (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ≤ ‖(U₀ - z • 1) x‖) (x : E) :
    min ‖e - z‖ g * ‖x‖ ≤ ‖(U₀ - z • 1) x‖ := by sorry
