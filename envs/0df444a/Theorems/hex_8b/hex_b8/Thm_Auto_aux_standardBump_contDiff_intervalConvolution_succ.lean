-- Prove2me | Theorems.hex_8b.hex_b8.Thm_Auto_aux_standardBump_contDiff_intervalConvolution_succ
-- name    : Auto.aux_standardBump_contDiff_intervalConvolution_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:59.988689+00:00
-- url     : https://prove2.me/theorems/8bb8cd99-95d6-439a-8f74-4de90cc27c96
-- title:
--   Auto: aux standard Bump cont Diff interval Convolution succ
-- statement:
--   For `existsUniversalPair`, a symmetric interval convolution adds one order of smoothness.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2716-L2731
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2716-L2731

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

theorem Auto.aux_standardBump_contDiff_intervalConvolution_succ
    (n : ℕ) (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1) (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      aux_standardBumpIntervalDensity r) := by sorry
