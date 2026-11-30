-- Prove2me | Theorems.hex_6a.hex_d1.Thm_Auto_aux_fourierReal_realConvolution
-- name    : Auto.aux_fourierReal_realConvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:35:00.459786+00:00
-- url     : https://prove2.me/theorems/6ad1e897-7736-5bf6-9cfb-a21c05924750
-- title:
--   Auto: aux fourier Real real Convolution
-- statement:
--   The Auto construction uses the aux fourier Real real Convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3995-L4021
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3995-L4021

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

theorem Auto.aux_fourierReal_realConvolution (f g : ℝ → ℝ)
    (hf : MemW0 f) (hg : MemW0 g) (u : ℝ) :
    aux_fourierReal (realConvolution f g) u =
      aux_fourierReal f u * aux_fourierReal g u := by sorry
