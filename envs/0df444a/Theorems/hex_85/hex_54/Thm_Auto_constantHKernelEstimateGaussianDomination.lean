-- Prove2me | Theorems.hex_85.hex_54.Thm_Auto_constantHKernelEstimateGaussianDomination
-- name    : Auto.constantHKernelEstimateGaussianDomination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:49:41.471059+00:00
-- url     : https://prove2.me/theorems/8554c68e-88b6-59a8-8b02-14127f3bb82a
-- title:
--   Auto: constant HKernel Estimate Gaussian Domination
-- statement:
--   Blueprint label `constant H kernel estimate Gaussian domination`.
--
--   The constant from `Auto.hKernelEstimateGaussianDomination`
--   satisfies
--
--   $$
--   C_{\mathrm{H\ kernel\ estimate\ Gaussian\ domination}}
--   =51^2\cdot2^{15}+12^2<2^{27}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1961-L1975
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1961-L1975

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

theorem Auto.constantHKernelEstimateGaussianDomination :
    C_hKernelEstimateGaussianDomination = 51 ^ 2 * 2 ^ 15 + 12 ^ 2 ∧
      C_hKernelEstimateGaussianDomination < 2 ^ 27 := by sorry
