-- Prove2me | Theorems.hex_7d.hex_90.Thm_scale_image_subset
-- name    : scale_image_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:05.070773+00:00
-- url     : https://prove2.me/theorems/7d90d14e-395d-5200-86ee-ed7e49f70315
-- title:
--   scale image subset: scale image subset
-- statement:
--   The scale image subset construction uses the scale image subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3455-L3458
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3455-L3458

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric

theorem scale_image_subset (G : ℂ → ℂ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (fun z => G ((s : ℂ) * z)) '' ball 0 1 ⊆ G '' ball 0 1 := by sorry
