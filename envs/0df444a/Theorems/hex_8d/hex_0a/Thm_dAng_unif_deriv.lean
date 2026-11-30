-- Prove2me | Theorems.hex_8d.hex_0a.Thm_dAng_unif_deriv
-- name    : dAng_unif_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:38.311299+00:00
-- url     : https://prove2.me/theorems/8d0a8de0-52d7-598f-ae65-ba145deeec71
-- title:
--   d Ang unif deriv: d Ang unif deriv
-- statement:
--   Uniform differentiability of `r ↦ ∂_θ γ_r(θ)` in `θ ∈ [0, 2π]`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L476-L513
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L476-L513

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem dAng_unif_deriv (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r| < δ → ∀ θ ∈ Icc 0 (2 * π),
      ‖dAng G s θ - dAng G r θ - (s - r) * dMix G r θ‖ ≤ ε * |s - r| := by sorry
