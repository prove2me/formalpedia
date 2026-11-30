-- Prove2me | Theorems.hex_56.hex_aa.Thm_image_mul_ofReal_closedBall
-- name    : image_mul_ofReal_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:48.738287+00:00
-- url     : https://prove2.me/theorems/56aa11bb-05cb-53e5-916c-85c035f16aa9
-- title:
--   image mul of Real closed Ball: image mul of Real closed Ball
-- statement:
--   The image mul of Real closed Ball construction uses the image mul of Real closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7406-L7411
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7406-L7411

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem image_mul_ofReal_closedBall {r : ℝ} (hr : 0 < r) :
    (fun η : ℂ => (r : ℂ) * η) '' closedBall 0 1 = closedBall 0 r := by sorry
