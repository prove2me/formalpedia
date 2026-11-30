-- Prove2me | Theorems.hex_72.hex_f3.Thm_equicontinuousAt_of_norm_le_one
-- name    : equicontinuousAt_of_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:53.344781+00:00
-- url     : https://prove2.me/theorems/72f309ba-a4fd-5577-a922-fc648bc7ebee
-- title:
--   equicontinuous At of norm le one: equicontinuous At of norm le one
-- statement:
--   Cauchy estimate: a holomorphic family bounded by `1` on `U` is equicontinuous at every
--   point of `U`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2345-L2383
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2345-L2383

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem equicontinuousAt_of_norm_le_one {ι : Type*} {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ 1) {z : ℂ}
    (hz : z ∈ U) : EquicontinuousAt F z := by sorry
