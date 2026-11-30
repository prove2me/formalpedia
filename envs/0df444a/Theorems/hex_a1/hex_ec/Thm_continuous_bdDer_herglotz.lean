-- Prove2me | Theorems.hex_a1.hex_ec.Thm_continuous_bdDer_herglotz
-- name    : continuous_bdDer_herglotz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:37:46.167138+00:00
-- url     : https://prove2.me/theorems/a1ece8d2-53be-5e4a-a0d8-5d015666eb5b
-- title:
--   continuous bd Der herglotz: continuous bd Der herglotz
-- statement:
--   The continuous bd Der herglotz construction uses the continuous bd Der herglotz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2448-L2458
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2448-L2458

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem continuous_bdDer_herglotz (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (k : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (a : CircFun) : Continuous (bdDer F (herglotzWave k a) r) := by sorry
