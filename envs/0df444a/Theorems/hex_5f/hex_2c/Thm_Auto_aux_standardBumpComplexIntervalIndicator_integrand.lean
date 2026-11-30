-- Prove2me | Theorems.hex_5f.hex_2c.Thm_Auto_aux_standardBumpComplexIntervalIndicator_integrand
-- name    : Auto.aux_standardBumpComplexIntervalIndicator_integrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:26.51026+00:00
-- url     : https://prove2.me/theorems/5f2c97ea-f01b-450d-b99f-54ecca2f8c93
-- title:
--   Auto: aux standard Bump Complex Interval Indicator integrand
-- statement:
--   For `Auto.standardBumpProperties`, this rewrites the
--    interval-indicator Fourier integrand
--   as an interval-restricted exponential.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1454-L1460
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1454-L1460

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

theorem Auto.aux_standardBumpComplexIntervalIndicator_integrand (r x : ℝ) :
    (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) •
      aux_standardBumpComplexIntervalIndicator r v) =
    Set.indicator (Set.Icc (-r) r)
      (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I)) := by sorry
