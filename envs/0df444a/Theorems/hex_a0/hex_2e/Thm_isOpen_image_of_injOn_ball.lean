-- Prove2me | Theorems.hex_a0.hex_2e.Thm_isOpen_image_of_injOn_ball
-- name    : isOpen_image_of_injOn_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:46.330157+00:00
-- url     : https://prove2.me/theorems/a02e173c-e18e-5839-95fa-c368301e0f05
-- title:
--   is Open image of inj On ball: is Open image of inj On ball
-- statement:
--   Open mapping for an injective holomorphic map on the unit disk.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3349-L3360
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3349-L3360

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric

theorem isOpen_image_of_injOn_ball {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : Set.InjOn G (ball 0 1)) {s : Set ℂ} (hs : s ⊆ ball 0 1) (hso : IsOpen s) :
    IsOpen (G '' s) := by sorry
