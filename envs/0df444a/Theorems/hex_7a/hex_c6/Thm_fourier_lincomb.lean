-- Prove2me | Theorems.hex_7a.hex_c6.Thm_fourier_lincomb
-- name    : fourier_lincomb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:02:58.976539+00:00
-- url     : https://prove2.me/theorems/7ac64e2f-b552-5abf-a65b-b7f8d3d2f173
-- title:
--   fourier lincomb: fourier lincomb
-- statement:
--   The fourier lincomb construction uses the fourier lincomb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3775-L3785
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3775-L3785

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fourier_lincomb {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) (a b z : ℂ) :
    𝓕 (fun ξ => a * f ξ + b * g ξ) z = a * 𝓕 f z + b * 𝓕 g z := by sorry
