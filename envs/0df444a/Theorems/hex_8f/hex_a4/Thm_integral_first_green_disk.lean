-- Prove2me | Theorems.hex_8f.hex_a4.Thm_integral_first_green_disk
-- name    : integral_first_green_disk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:41.976075+00:00
-- url     : https://prove2.me/theorems/8fa4daaa-414d-54b8-b1e8-bdc001b25336
-- title:
--   integral first green disk: integral first green disk
-- statement:
--   **Green's first identity on the disk** for a function vanishing on `𝕋`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7985-L8042
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7985-L8042

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_first_green_disk {O : Set ℂ} (hO : IsOpen O) (hDO : closedBall (0 : ℂ) 1 ⊆ O)
    {W : ℂ → ℝ} (hW : ContDiffOn ℝ 2 W O) (hW0 : ∀ z ∈ sphere (0 : ℂ) 1, W z = 0) :
    ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ W z‖ ^ 2 = -∫ z in ball (0 : ℂ) 1, W z * Laplacian.laplacian W z := by sorry
