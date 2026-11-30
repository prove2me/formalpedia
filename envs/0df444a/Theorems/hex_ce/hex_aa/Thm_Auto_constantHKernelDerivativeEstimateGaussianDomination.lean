-- Prove2me | Theorems.hex_ce.hex_aa.Thm_Auto_constantHKernelDerivativeEstimateGaussianDomination
-- name    : Auto.constantHKernelDerivativeEstimateGaussianDomination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:30:22.566129+00:00
-- url     : https://prove2.me/theorems/ceaaf544-adfd-49e2-8053-263778d965d7
-- title:
--   Auto: constant HKernel Derivative Estimate Gaussian Domination
-- statement:
--   Blueprint label `constant H kernel derivative estimate Gaussian domination`.
--
--   The constant from
--   `Auto.hKernelDerivativeEstimateGaussianDomination` satisfies
--
--   $$
--   C_{\mathrm{H\ kernel\ derivative\ estimate\ Gaussian\ domination}}
--   <2^{30}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2425-L2453
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2425-L2453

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

theorem Auto.constantHKernelDerivativeEstimateGaussianDomination :
    C_hKernelDerivativeEstimateGaussianDomination < 2 ^ 30 := by sorry
