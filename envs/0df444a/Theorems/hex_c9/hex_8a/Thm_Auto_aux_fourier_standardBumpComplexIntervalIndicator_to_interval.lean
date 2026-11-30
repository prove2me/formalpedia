-- Prove2me | Theorems.hex_c9.hex_8a.Thm_Auto_aux_fourier_standardBumpComplexIntervalIndicator_to_interval
-- name    : Auto.aux_fourier_standardBumpComplexIntervalIndicator_to_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:17.523604+00:00
-- url     : https://prove2.me/theorems/c98a5f7e-49b0-5569-b13e-abfd426ade57
-- title:
--   Auto: aux fourier standard Bump Complex Interval Indicator to interval
-- statement:
--   For `Auto.standardBumpProperties`, this expresses the Fourier
--    transform of a complex
--   interval indicator as an interval integral.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1467-L1474
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1467-L1474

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

theorem Auto.aux_fourier_standardBumpComplexIntervalIndicator_to_interval (r x : ℝ) (hr : 0 ≤ r) :
    𝓕 (aux_standardBumpComplexIntervalIndicator r) x =
      ∫ v : ℝ in -r..r,
        Complex.exp ((-2 * Real.pi * v * x : ℝ) * Complex.I) := by sorry
