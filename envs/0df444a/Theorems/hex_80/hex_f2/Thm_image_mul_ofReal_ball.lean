-- Prove2me | Theorems.hex_80.hex_f2.Thm_image_mul_ofReal_ball
-- name    : image_mul_ofReal_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:46.321136+00:00
-- url     : https://prove2.me/theorems/80f2bf97-c064-5944-af43-18a2373496c9
-- title:
--   image mul of Real ball: image mul of Real ball
-- statement:
--   The image mul of Real ball construction uses the image mul of Real ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7399-L7404
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7399-L7404

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem image_mul_ofReal_ball {r : ℝ} (hr : 0 < r) :
    (fun η : ℂ => (r : ℂ) * η) '' ball 0 1 = ball 0 r := by sorry
