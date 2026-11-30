-- Prove2me | Theorems.hex_a1.hex_f7.Thm_conj_fourierInv_of_real
-- name    : conj_fourierInv_of_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:57.41648+00:00
-- url     : https://prove2.me/theorems/a1f70b25-3d37-53d8-9d68-3afba5b76713
-- title:
--   conj fourier Inv of real: conj fourier Inv of real
-- statement:
--   The conj fourier Inv of real construction uses the conj fourier Inv of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3833-L3842
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3833-L3842

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem conj_fourierInv_of_real (ψ : ℂ → ℂ) (hψ : ∀ x, conj (ψ x) = ψ x) (x : ℂ) :
    conj (𝓕⁻ ψ x) = 𝓕 ψ x := by sorry
