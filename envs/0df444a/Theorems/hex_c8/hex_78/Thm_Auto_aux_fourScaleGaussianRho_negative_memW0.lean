-- Prove2me | Theorems.hex_c8.hex_78.Thm_Auto_aux_fourScaleGaussianRho_negative_memW0
-- name    : Auto.aux_fourScaleGaussianRho_negative_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:03:35.018653+00:00
-- url     : https://prove2.me/theorems/c878b9aa-2a31-543a-b784-03c21442e3f9
-- title:
--   Auto: aux four Scale Gaussian Rho negative mem W0
-- statement:
--   The negative-band scale tuple satisfies the four-scale hypotheses.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3644-L3665
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3644-L3665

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

theorem Auto.aux_fourScaleGaussianRho_negative_memW0 (a : ℤ → ℝ) (ha : SpacedSequence a)
    (r h : ℤ) (nu : ℝ) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      ((2 : ℝ) ^ h * a r) ((2 : ℝ) ^ h * a (r + 1))
      ((2 : ℝ) ^ h * a r) ((2 : ℝ) ^ (h + 1) * a r) nu) := by sorry
