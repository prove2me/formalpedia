-- Prove2me | Theorems.hex_9a.hex_5d.Thm_Auto_aux_fourier_standardBumpComplexIntervalDensity
-- name    : Auto.aux_fourier_standardBumpComplexIntervalDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:46.704396+00:00
-- url     : https://prove2.me/theorems/9a5d26ca-b42a-4184-8fc4-e8b1b47a54d3
-- title:
--   Auto: aux fourier standard Bump Complex Interval Density
-- statement:
--   For `Auto.standardBumpProperties`, this evaluates the Fourier
--    transform of a normalized
--   complex short-interval density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1539-L1545
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1539-L1545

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

theorem Auto.aux_fourier_standardBumpComplexIntervalDensity (r x : ℝ) (hr : 0 < r) :
    𝓕 (fun t : ℝ => (2 * r : ℂ)⁻¹ * aux_standardBumpComplexIntervalIndicator r t) x =
      (Real.sinc (2 * Real.pi * r * x) : ℂ) := by sorry
