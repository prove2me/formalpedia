-- Prove2me | Theorems.hex_94.hex_96.Thm_Auto_aux_fourier_standardBumpComplexIntervalIndicator
-- name    : Auto.aux_fourier_standardBumpComplexIntervalIndicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:24.3568+00:00
-- url     : https://prove2.me/theorems/9496a100-3714-449e-94b5-2ae80226c92a
-- title:
--   Auto: aux fourier standard Bump Complex Interval Indicator
-- statement:
--   For `Auto.standardBumpProperties`, this identifies the complex
--    interval Fourier transform
--   with the real-valued factor used in `standardBumpFinite`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1514-L1519
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1514-L1519

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_fourier_standardBumpComplexIntervalIndicator (r x : ℝ) (hr : 0 ≤ r) :
    𝓕 (aux_standardBumpComplexIntervalIndicator r) x =
      (aux_intervalIndicatorFourier r x : ℂ) := by sorry
