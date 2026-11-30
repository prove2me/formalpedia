-- Prove2me | Theorems.hex_59.hex_fc.Thm_Auto_aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
-- name    : Auto.aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:16:47.403344+00:00
-- url     : https://prove2.me/theorems/59fc62a7-f4c5-5fe8-98c5-4db8444f93c9
-- title:
--   Auto: aux C h Kernel Derivative Estimate Gaussian Domination nonneg
-- statement:
--   This auxiliary sign check is needed when combining the differentiated component estimates
--   into the derivative kernel majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L440-L455
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L440-L455

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg :
    0 ≤ C_hKernelDerivativeEstimateGaussianDomination := by sorry
