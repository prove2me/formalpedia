-- Prove2me | Theorems.hex_8d.hex_a7.Thm_integral_green_disk_zero
-- name    : integral_green_disk_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:30.3047+00:00
-- url     : https://prove2.me/theorems/8da79de5-bba6-5122-ae01-1b230d651ba7
-- title:
--   integral green disk zero: integral green disk zero
-- statement:
--   **Green's identity on the disk for vanishing Cauchy data.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7926-L7935
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7926-L7935

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_green_disk_zero {O : Set ℂ} (hO : IsOpen O) (hDO : closedBall (0 : ℂ) 1 ⊆ O)
    {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O) (hΨ2 : ContDiffOn ℝ 2 Ψ (ball 0 1))
    (hW : ContDiffOn ℝ 2 W O) {M : ℝ}
    (hΔΨ : ∀ z ∈ ball (0 : ℂ) 1, |Laplacian.laplacian Ψ z| ≤ M)
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, Ψ z = 0 ∧ fderiv ℝ Ψ z = 0) :
    ∫ z in ball (0 : ℂ) 1, (Ψ z * Laplacian.laplacian W z - W z * Laplacian.laplacian Ψ z) =
      0 := by sorry
