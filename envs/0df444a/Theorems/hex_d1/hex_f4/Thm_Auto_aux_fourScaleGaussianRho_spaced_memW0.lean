-- Prove2me | Theorems.hex_d1.hex_f4.Thm_Auto_aux_fourScaleGaussianRho_spaced_memW0
-- name    : Auto.aux_fourScaleGaussianRho_spaced_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:02:00.093206+00:00
-- url     : https://prove2.me/theorems/d1f44934-268e-53c7-9845-f349a576da3b
-- title:
--   Auto: aux four Scale Gaussian Rho spaced mem W0
-- statement:
--   The central-band scale tuple satisfies the four-scale hypotheses.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3601-L3613
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3601-L3613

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

theorem Auto.aux_fourScaleGaussianRho_spaced_memW0 (a : ℤ → ℝ) (ha : SpacedSequence a)
    (r : ℤ) (nu : ℝ) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      (a (r - 1)) (a r) (a (r - 1)) (a r) nu) := by sorry
