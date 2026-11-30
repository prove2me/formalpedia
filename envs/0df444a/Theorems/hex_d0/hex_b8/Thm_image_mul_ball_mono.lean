-- Prove2me | Theorems.hex_d0.hex_b8.Thm_image_mul_ball_mono
-- name    : image_mul_ball_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:46:35.157441+00:00
-- url     : https://prove2.me/theorems/d0b88b4b-20ce-58af-a463-7b476c8b0f6a
-- title:
--   image mul ball mono: image mul ball mono
-- statement:
--   The image mul ball mono construction uses the image mul ball mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3411-L3423
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3411-L3423

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric

theorem image_mul_ball_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun z : ℂ => (a : ℂ) * z) '' ball 0 1 ⊆ (fun z : ℂ => (b : ℂ) * z) '' ball 0 1 := by sorry
