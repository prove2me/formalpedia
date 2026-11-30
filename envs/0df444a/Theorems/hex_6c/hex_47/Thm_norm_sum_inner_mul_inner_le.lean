-- Prove2me | Theorems.hex_6c.hex_47.Thm_norm_sum_inner_mul_inner_le
-- name    : norm_sum_inner_mul_inner_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:40:22.488284+00:00
-- url     : https://prove2.me/theorems/6c47e2f4-34c3-5681-8d7d-53143cbccbf7
-- title:
--   norm sum inner mul inner le: norm sum inner mul inner le
-- statement:
--   Cauchy–Schwarz and Bessel: `|Σ ωᵢ ⟪uᵢ, p⟫ ⟪q, vᵢ⟫| ≤ ‖p‖ ‖q‖` for orthonormal families and
--   `|ωᵢ| ≤ 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L893-L910
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L893-L910

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_sum_inner_mul_inner_le {n : ℕ} {u v : Fin n → L2N} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (ω : Fin n → ℂ) (hω : ∀ i, ‖ω i‖ ≤ 1) (p q : L2N) :
    ‖∑ i, ω i * (⟪u i, p⟫_ℂ * ⟪q, v i⟫_ℂ)‖ ≤ ‖p‖ * ‖q‖ := by sorry
