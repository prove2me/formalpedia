-- Prove2me | Theorems.hex_cd.hex_92.Thm_fderiv_herglotzWave_apply
-- name    : fderiv_herglotzWave_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:29:01.27921+00:00
-- url     : https://prove2.me/theorems/cd920179-3c06-5950-a8e7-a043827ba2c7
-- title:
--   fderiv herglotz Wave apply: fderiv herglotz Wave apply
-- statement:
--   The fderiv herglotz Wave apply construction uses the fderiv herglotz Wave apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8986-L8994
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8986-L8994

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem fderiv_herglotzWave_apply (k : ℝ) (a : CircFun) (z w : ℂ) :
    fderiv ℝ (herglotzWave k a) z w = (-(I * k / 2)) *
      (w * herglotzVec k a z 0 + conj w * circCoeff (-1) (herglotzDir k a z)) := by sorry
