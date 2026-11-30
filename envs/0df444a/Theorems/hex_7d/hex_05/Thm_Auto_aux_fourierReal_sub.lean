-- Prove2me | Theorems.hex_7d.hex_05.Thm_Auto_aux_fourierReal_sub
-- name    : Auto.aux_fourierReal_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:34:49.360666+00:00
-- url     : https://prove2.me/theorems/7d058e3e-aa90-5a05-b8c9-ccce925df845
-- title:
--   Auto: aux fourier Real sub
-- statement:
--   Raw one-dimensional Fourier integration is linear on Wiener functions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1210-L1249
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1210-L1249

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

theorem Auto.aux_fourierReal_sub (f g : ℝ → ℝ)
    (hf : MemW0 f) (hg : MemW0 g) (u : ℝ) :
    aux_fourierReal (fun x => f x - g x) u =
      aux_fourierReal f u - aux_fourierReal g u := by sorry
