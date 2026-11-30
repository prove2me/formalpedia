-- Prove2me | Theorems.hex_80.hex_c3.Thm_fourierChar_eq_planeWave
-- name    : fourierChar_eq_planeWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:01.81741+00:00
-- url     : https://prove2.me/theorems/80c36370-1b8d-4c45-96a5-f00e4963b4f8
-- title:
--   fourier Char eq plane Wave: fourier Char eq plane Wave
-- statement:
--   The fourier Char eq plane Wave construction uses the fourier Char eq plane Wave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4496-L4498
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4496-L4498

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fourierChar_eq_planeWave (ξ z : ℂ) : ((𝐞 (-⟪z, ξ⟫_ℝ) : Circle) : ℂ) = planeWave ξ z := by sorry
