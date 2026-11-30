-- Prove2me | Theorems.hex_52.hex_10.Thm_Auto_aux_standardBumpIntervalDensity_nonneg
-- name    : Auto.aux_standardBumpIntervalDensity_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:36.312061+00:00
-- url     : https://prove2.me/theorems/5210d2d7-c071-5479-8d50-8285bf449a3f
-- title:
--   Auto: aux standard Bump Interval Density nonneg
-- statement:
--   For `Auto.standardBumpProperties`, a nonnegative radius gives
--    a nonnegative normalized
--   interval density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L833-L837
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L833-L837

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

theorem Auto.aux_standardBumpIntervalDensity_nonneg (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    0 ≤ aux_standardBumpIntervalDensity r t := by sorry
