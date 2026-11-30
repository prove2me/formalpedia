-- Prove2me | Theorems.hex_89.hex_0d.Thm_Auto_aux_fourierReal_gaussianRescale
-- name    : Auto.aux_fourierReal_gaussianRescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:18:47.585886+00:00
-- url     : https://prove2.me/theorems/890d8a08-2da4-5e8e-9317-9d1b111b0067
-- title:
--   Auto: aux fourier Real gaussian Rescale
-- statement:
--   The normalized rescaled Gaussian has its expected raw Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1372-L1376
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1372-L1376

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

theorem Auto.aux_fourierReal_gaussianRescale (t : ℝ) (ht : 0 < t) (ξ : ℝ) :
    aux_fourierReal (gaussianRescale t) ξ =
      (Auto.gaussian (t * ξ) : ℂ) := by sorry
