-- Prove2me | Theorems.hex_ad.hex_79.Thm_scale_image_mono
-- name    : scale_image_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:00.995339+00:00
-- url     : https://prove2.me/theorems/ad79d8b8-3826-5906-b4ca-d16cfeba15c8
-- title:
--   scale image mono: scale image mono
-- statement:
--   The scale image mono construction uses the scale image mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3450-L3453
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3450-L3453

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric

theorem scale_image_mono (G : ℂ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun z => G ((a : ℂ) * z)) '' ball 0 1 ⊆ (fun z => G ((b : ℂ) * z)) '' ball 0 1 := by sorry
