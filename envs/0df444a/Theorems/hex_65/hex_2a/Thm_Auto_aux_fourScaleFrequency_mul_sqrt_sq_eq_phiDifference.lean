-- Prove2me | Theorems.hex_65.hex_2a.Thm_Auto_aux_fourScaleFrequency_mul_sqrt_sq_eq_phiDifference
-- name    : Auto.aux_fourScaleFrequency_mul_sqrt_sq_eq_phiDifference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:00:03.60794+00:00
-- url     : https://prove2.me/theorems/652a4ed9-111e-5816-aca7-fae1f73b978c
-- title:
--   Auto: aux four Scale Frequency mul sqrt sq eq phi Difference
-- statement:
--   The endpoint four-scale frequency is cancelled by two square-root Gaussian factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4099-L4123
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4099-L4123

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_fourScaleFrequency_mul_sqrt_sq_eq_phiDifference
    (phiHat : ℝ → ℂ) (muMinus muPlus lambdaMinus lambdaPlus u : ℝ)
    (hmuMinus : 0 < muMinus) (hmuScale : 2 * muMinus ≤ muPlus) :
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus (-1 : ℝ) u *
      (Real.sqrt (Auto.gaussian (muMinus * u) -
        Auto.gaussian (muPlus * u)) : ℂ) *
      (Real.sqrt (Auto.gaussian (muMinus * u) -
        Auto.gaussian (muPlus * u)) : ℂ) =
      phiHat (lambdaMinus * u) - phiHat (lambdaPlus * u) := by sorry
