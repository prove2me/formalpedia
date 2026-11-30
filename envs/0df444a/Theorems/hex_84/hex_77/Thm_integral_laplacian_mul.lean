-- Prove2me | Theorems.hex_84.hex_77.Thm_integral_laplacian_mul
-- name    : integral_laplacian_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:41.298226+00:00
-- url     : https://prove2.me/theorems/8477621f-dbdc-5994-a7d3-73984bda9391
-- title:
--   integral laplacian mul: integral laplacian mul
-- statement:
--   `∫ Δw ψ = ∫ w Δψ` for `C²` functions, `w` compactly supported.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3668-L3683
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3668-L3683

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_laplacian_mul {w ψ : ℂ → ℂ} (hw : ContDiff ℝ 2 w) (hψ : ContDiff ℝ 2 ψ)
    (hwc : HasCompactSupport w) :
    ∫ x, Laplacian.laplacian w x * ψ x = ∫ x, w x * Laplacian.laplacian ψ x := by sorry
