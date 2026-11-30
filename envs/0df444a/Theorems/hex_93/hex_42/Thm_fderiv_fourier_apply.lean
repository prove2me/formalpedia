-- Prove2me | Theorems.hex_93.hex_42.Thm_fderiv_fourier_apply
-- name    : fderiv_fourier_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:07.413819+00:00
-- url     : https://prove2.me/theorems/9342fa25-840c-51e5-b5c2-d3c7bbd87f5b
-- title:
--   fderiv fourier apply: fderiv fourier apply
-- statement:
--   The fderiv fourier apply construction uses the fderiv fourier apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3883-L3893
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3883-L3893

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fderiv_fourier_apply {H : ℂ → ℂ} (hH : Integrable H)
    (hH1 : Integrable fun ξ => ‖ξ‖ * ‖H ξ‖) (z v : ℂ) :
    fderiv ℝ (𝓕 H) z v = 𝓕 (fun ξ => (-(2 * π * I) * (⟪ξ, v⟫_ℝ : ℂ)) * H ξ) z := by sorry
