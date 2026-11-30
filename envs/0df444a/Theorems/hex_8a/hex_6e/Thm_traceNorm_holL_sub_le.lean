-- Prove2me | Theorems.hex_8a.hex_6e.Thm_traceNorm_holL_sub_le
-- name    : traceNorm_holL_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:14.409127+00:00
-- url     : https://prove2.me/theorems/8a6e4186-1150-50e4-9e95-20e3906ea6e4
-- title:
--   trace Norm hol L sub le: trace Norm hol L sub le
-- statement:
--   Quantitative trace-norm estimate for `L_s - L_r`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1021-L1096
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1021-L1096

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem traceNorm_holL_sub_le (hG : DifferentiableOn ℂ G (ball 0 1)) {r s : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) {δ₁ δ₂ K : ℝ}
    (hJ : ∀ θ ∈ Icc 0 (2 * π), |jac G s θ - jac G r θ| ≤ δ₁)
    (ha : ∀ θ ∈ Icc 0 (2 * π), ‖holVec G k s θ - holVec G k r θ‖ ≤ δ₂)
    (hK : ∀ θ ∈ Icc 0 (2 * π), |jac G r θ| ≤ K) :
    traceNorm (holL G k s - holL G k r) ≤
      ENNReal.ofReal (k ^ 2 / 2 * (2 * π) * (δ₁ + 2 * K * δ₂)) := by sorry
