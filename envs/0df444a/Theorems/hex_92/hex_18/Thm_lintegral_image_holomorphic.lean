-- Prove2me | Theorems.hex_92.hex_18.Thm_lintegral_image_holomorphic
-- name    : lintegral_image_holomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:35:17.159151+00:00
-- url     : https://prove2.me/theorems/921830e8-1db5-56b5-b499-4d8d6a9d8320
-- title:
--   lintegral image holomorphic: lintegral image holomorphic
-- statement:
--   Change of variables for an injective holomorphic map.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7588-L7600
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7588-L7600

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem lintegral_image_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ Ω) (hinj : InjOn Φ Ω) (g : ℂ → ENNReal) :
    ∫⁻ w in Φ '' Ω, g w = ∫⁻ z in Ω, ENNReal.ofReal (‖deriv Φ z‖ ^ 2) * g (Φ z) := by sorry
