-- Prove2me | Theorems.hex_c6.hex_60.Thm_Auto_aux_standardBump_fourier_even
-- name    : Auto.aux_standardBump_fourier_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:03:49.422394+00:00
-- url     : https://prove2.me/theorems/c66075f3-1546-53cd-995d-a9c6043d018c
-- title:
--   Auto: aux standard Bump fourier even
-- statement:
--   The Auto construction uses the aux standard Bump fourier even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3695-L3706
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3695-L3706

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

theorem Auto.aux_standardBump_fourier_even (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (-xi) =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) xi := by sorry
