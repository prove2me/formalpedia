-- Prove2me | Theorems.hex_73.hex_ea.Thm_norm_holW_sub_le
-- name    : norm_holW_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:25:20.421134+00:00
-- url     : https://prove2.me/theorems/73eae4e4-1e37-5ac9-8a3b-a5853f96f793
-- title:
--   norm hol W sub le: norm hol W sub le
-- statement:
--   Comparison of angular transports with different coefficients.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1373-L1423
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1373-L1423

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem norm_holW_sub_le (hG : DifferentiableOn ℂ G (ball 0 1)) {k₁ k₂ r s : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) {ε : ℝ}
    (hε : ∀ θ ∈ Icc 0 (2 * π), ‖coefAng G k₂ s θ - coefAng G k₁ r θ‖ ≤ ε)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    ‖holW G k₂ s θ - holW G k₁ r θ‖ ≤ ε * θ := by sorry
