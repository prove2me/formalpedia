-- Prove2me | Theorems.hex_54.hex_8d.Thm_integrable_radial_mul
-- name    : integrable_radial_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:56.998235+00:00
-- url     : https://prove2.me/theorems/548dfe51-b5ea-586d-a9e7-1cb0da219488
-- title:
--   integrable radial mul: integrable radial mul
-- statement:
--   The integrable radial mul construction uses the integrable radial mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3197-L3205
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3197-L3205

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integrable_radial_mul {χ0 : ℝ → ℝ} (hχ : Continuous χ0) {ρ1 : ℝ}
    (hχ0 : ∀ r, ρ1 ≤ r → χ0 r = 0) {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 ρ1)) :
    Integrable fun y : ℂ => (χ0 ‖y‖ : ℂ) * g y := by sorry
