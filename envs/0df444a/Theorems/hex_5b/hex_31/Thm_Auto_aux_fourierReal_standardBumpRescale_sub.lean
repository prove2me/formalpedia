-- Prove2me | Theorems.hex_5b.hex_31.Thm_Auto_aux_fourierReal_standardBumpRescale_sub
-- name    : Auto.aux_fourierReal_standardBumpRescale_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:40.456821+00:00
-- url     : https://prove2.me/theorems/5b318594-3240-5325-bd49-8bf571be4bef
-- title:
--   Auto: aux fourier Real standard Bump Rescale sub
-- statement:
--   Raw Fourier transform of a difference of two positively rescaled standard bumps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1252-L1260
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1252-L1260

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

theorem Auto.aux_fourierReal_standardBumpRescale_sub (s t u : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    aux_fourierReal (fun x => standardBumpRescale s x - standardBumpRescale t x) u =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (s * u) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (t * u) := by sorry
