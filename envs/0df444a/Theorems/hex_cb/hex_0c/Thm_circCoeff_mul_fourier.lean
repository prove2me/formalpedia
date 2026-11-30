-- Prove2me | Theorems.hex_cb.hex_0c.Thm_circCoeff_mul_fourier
-- name    : circCoeff_mul_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:39:07.81728+00:00
-- url     : https://prove2.me/theorems/cb0c7bb2-fc9c-51d2-9187-8df430ce7340
-- title:
--   circ Coeff mul fourier: circ Coeff mul fourier
-- statement:
--   The circ Coeff mul fourier construction uses the circ Coeff mul fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8906-L8913
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8906-L8913

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem circCoeff_mul_fourier (j m : ℤ) (g : CircFun) :
    circCoeff j (g * fourier m) = circCoeff (j - m) g := by sorry
