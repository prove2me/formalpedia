-- Prove2me | Theorems.hex_66.hex_f4.Thm_integral_green_disk_dirichlet
-- name    : integral_green_disk_dirichlet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:37.775985+00:00
-- url     : https://prove2.me/theorems/66f4df28-dbbd-5cdf-ac49-1f5fcd7e834a
-- title:
--   integral green disk dirichlet: integral green disk dirichlet
-- statement:
--   **Green's second identity on the disk** for two functions vanishing on `𝕋`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7938-L7946
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7938-L7946

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_green_disk_dirichlet {O : Set ℂ} (hO : IsOpen O)
    (hDO : closedBall (0 : ℂ) 1 ⊆ O) {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O)
    (hΨ2 : ContDiffOn ℝ 2 Ψ (ball 0 1)) (hW : ContDiffOn ℝ 2 W O) {M : ℝ}
    (hΔΨ : ∀ z ∈ ball (0 : ℂ) 1, |Laplacian.laplacian Ψ z| ≤ M)
    (hΨ0 : ∀ z ∈ sphere (0 : ℂ) 1, Ψ z = 0) (hW0 : ∀ z ∈ sphere (0 : ℂ) 1, W z = 0) :
    ∫ z in ball (0 : ℂ) 1, (Ψ z * Laplacian.laplacian W z - W z * Laplacian.laplacian Ψ z) =
      0 := by sorry
