-- Prove2me | Theorems.hex_93.hex_7b.Thm_scale_image_eq
-- name    : scale_image_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:21.436737+00:00
-- url     : https://prove2.me/theorems/937bf997-5683-5fc3-ba1a-495fde8bc8b7
-- title:
--   scale image eq: scale image eq
-- statement:
--   The scale image eq construction uses the scale image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3446-L3448
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3446-L3448

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric

theorem scale_image_eq (G : ℂ → ℂ) (s : ℝ) :
    (fun z => G ((s : ℂ) * z)) '' ball 0 1 = G '' ((fun z : ℂ => (s : ℂ) * z) '' ball 0 1) := by sorry
