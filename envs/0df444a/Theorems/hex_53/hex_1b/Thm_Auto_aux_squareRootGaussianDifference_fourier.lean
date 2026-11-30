-- Prove2me | Theorems.hex_53.hex_1b.Thm_Auto_aux_squareRootGaussianDifference_fourier
-- name    : Auto.aux_squareRootGaussianDifference_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:28:36.965814+00:00
-- url     : https://prove2.me/theorems/531b0b5c-d2e0-509b-bb61-78b4a0931a79
-- title:
--   Auto: aux square Root Gaussian Difference fourier
-- statement:
--   The one-dimensional square-root multiplier has the prescribed Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1316-L1369
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1316-L1369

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

theorem Auto.aux_squareRootGaussianDifference_fourier {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (ξ : ℝ) :
    aux_fourierReal (squareRootGaussianDifference a ha j) ξ =
      (Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ)) : ℂ) := by sorry
