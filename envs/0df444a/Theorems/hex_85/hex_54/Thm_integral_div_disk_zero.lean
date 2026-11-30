-- Prove2me | Theorems.hex_85.hex_54.Thm_integral_div_disk_zero
-- name    : integral_div_disk_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:10:32.907137+00:00
-- url     : https://prove2.me/theorems/8554beba-1f2d-4e33-a384-450ff9569a55
-- title:
--   integral div disk zero: integral div disk zero
-- statement:
--   **Divergence theorem on the disk** for a field vanishing on the boundary: if `P 1, P I` are
--   `C¹` in `𝔻`, continuous on `𝔻̄`, vanish on `𝕋`, and have bounded divergence, then the integral
--   of the divergence over `𝔻` vanishes.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7787-L7888
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7787-L7888

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_div_disk_zero {P : ℂ → ℂ → ℝ}
    (hP1 : ∀ v, ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 (P v) z)
    (hPc : ∀ v, ContinuousOn (P v) (closedBall 0 1))
    (hP0 : ∀ v, ∀ z ∈ sphere (0 : ℂ) 1, P v z = 0) {K : ℝ}
    (hD : ∀ z ∈ ball (0 : ℂ) 1,
      |fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I| ≤ K) :
    ∫ z in ball (0 : ℂ) 1, (fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I) = 0 := by sorry
