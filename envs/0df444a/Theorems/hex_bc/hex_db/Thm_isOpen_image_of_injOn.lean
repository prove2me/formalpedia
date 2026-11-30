-- Prove2me | Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn
-- name    : isOpen_image_of_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:59:36.442129+00:00
-- url     : https://prove2.me/theorems/bcdb40b5-719d-5f66-ad10-13ab901793b8
-- title:
--   is Open image of inj On: is Open image of inj On
-- statement:
--   Open mapping theorem for injective holomorphic maps on a connected open set.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2529-L2545
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2529-L2545

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem isOpen_image_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {s : Set ℂ} (hs : s ⊆ U)
    (hso : IsOpen s) : IsOpen (f '' s) := by sorry
