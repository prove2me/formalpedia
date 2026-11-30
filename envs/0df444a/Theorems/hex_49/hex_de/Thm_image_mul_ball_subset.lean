-- Prove2me | Theorems.hex_49.hex_de.Thm_image_mul_ball_subset
-- name    : image_mul_ball_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:51.428135+00:00
-- url     : https://prove2.me/theorems/49de3fb4-188d-5aa4-a6d6-ca8c179c9aec
-- title:
--   image mul ball subset: image mul ball subset
-- statement:
--   The rescaled disks `s • 𝔻`, `0 < s < 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3404-L3409
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3404-L3409

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric

theorem image_mul_ball_subset {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (fun z : ℂ => (s : ℂ) * z) '' ball 0 1 ⊆ ball 0 1 := by sorry
