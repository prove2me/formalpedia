-- Prove2me | Theorems.hex_64.hex_29.Thm_differentiableOn_scale
-- name    : differentiableOn_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:50:37.742816+00:00
-- url     : https://prove2.me/theorems/64298ada-ade6-5570-8fe6-5578a7ad5666
-- title:
--   differentiable On scale: differentiable On scale
-- statement:
--   The differentiable On scale construction uses the differentiable On scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3540-L3546
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3540-L3546

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)

theorem differentiableOn_scale (hG : DifferentiableOn ℂ G (ball 0 1)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : DifferentiableOn ℂ (fun z => G ((s : ℂ) * z)) (ball 0 1) := by sorry
