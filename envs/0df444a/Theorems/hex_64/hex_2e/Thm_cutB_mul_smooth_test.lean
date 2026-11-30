-- Prove2me | Theorems.hex_64.hex_2e.Thm_cutB_mul_smooth_test
-- name    : cutB_mul_smooth_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:16:14.893131+00:00
-- url     : https://prove2.me/theorems/642e9650-abd3-56d1-943e-53200b4e17dc
-- title:
--   cut B mul smooth test: cut B mul smooth test
-- statement:
--   Cut-offs of functions smooth near `𝔻̄` are test functions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L214-L244
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L214-L244

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem cutB_mul_smooth_test {w : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 R)) {t : ℝ} (ht : 0 < t) :
    (fun x => cutB t x * w x) ∈ testFunctions (ball (0 : ℂ) 1) := by sorry
