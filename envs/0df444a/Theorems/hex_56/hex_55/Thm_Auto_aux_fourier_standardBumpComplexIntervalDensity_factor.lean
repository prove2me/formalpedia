-- Prove2me | Theorems.hex_56.hex_55.Thm_Auto_aux_fourier_standardBumpComplexIntervalDensity_factor
-- name    : Auto.aux_fourier_standardBumpComplexIntervalDensity_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:46.632724+00:00
-- url     : https://prove2.me/theorems/56554207-6e0f-4cfa-8e6a-2e36ef0d4139
-- title:
--   Auto: aux fourier standard Bump Complex Interval Density factor
-- statement:
--   For `Auto.standardBumpProperties`, this puts a normalized
--    short-interval Fourier factor
--   in the exact sinc form occurring in the finite product.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1552-L1559
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1552-L1559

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

theorem Auto.aux_fourier_standardBumpComplexIntervalDensity_factor (i : ℕ) (x : ℝ) :
    𝓕 (fun t : ℝ => (2 * aux_standardBumpRadius i : ℂ)⁻¹ *
      aux_standardBumpComplexIntervalIndicator (aux_standardBumpRadius i) t) x =
      (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) : ℂ) := by sorry
