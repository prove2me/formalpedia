-- Prove2me | Theorems.hex_81.hex_55.Thm_Auto_aux_standardBumpFourier_integrable
-- name    : Auto.aux_standardBumpFourier_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:09:57.725275+00:00
-- url     : https://prove2.me/theorems/815586c5-bb45-57d9-a852-b826c92ac3fd
-- title:
--   Auto: aux standard Bump Fourier integrable
-- statement:
--   The Auto construction uses the aux standard Bump Fourier integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4264-L4269
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4264-L4269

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

theorem Auto.aux_standardBumpFourier_integrable :
    Integrable (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) := by sorry
