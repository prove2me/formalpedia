-- Prove2me | Theorems.hex_99.hex_a8.Thm_continuous_circleCurve
-- name    : continuous_circleCurve
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:35.239678+00:00
-- url     : https://prove2.me/theorems/99a858ff-07bf-5dbb-8386-c7211891d032
-- title:
--   continuous circle Curve: continuous circle Curve
-- statement:
--   The continuous circle Curve construction uses the continuous circle Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2183-L2187
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2183-L2187

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem continuous_circleCurve (F : ℂ → ℂ) {U : Set ℂ} (hDU : closedBall (0 : ℂ) 1 ⊆ U)
    (hF : DifferentiableOn ℂ F U) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Continuous fun θ : ℝ => F (r * exp (θ * I)) := by sorry
