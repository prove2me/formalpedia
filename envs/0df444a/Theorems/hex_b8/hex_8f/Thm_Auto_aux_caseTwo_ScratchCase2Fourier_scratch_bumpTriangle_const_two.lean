-- Prove2me | Theorems.hex_b8.hex_8f.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_bumpTriangle_const_two
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_bumpTriangle_const_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:39:45.677028+00:00
-- url     : https://prove2.me/theorems/b88f43df-6890-5f36-b16d-ca2798c57004
-- title:
--   Scratch Case2 Fourier: scratch bump Triangle const two
-- statement:
--   The Scratch Case2 Fourier construction uses the scratch bump Triangle const two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8391-L8394
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8391-L8394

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
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_bumpTriangle_const_two :
    aux_C_bumpTriangleNat 1 1 2 2 = C_bumpTriangle 1 1 2 2 := by sorry
