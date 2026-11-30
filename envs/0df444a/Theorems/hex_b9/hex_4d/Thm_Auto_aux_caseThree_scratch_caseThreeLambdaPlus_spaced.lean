-- Prove2me | Theorems.hex_b9.hex_4d.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaPlus_spaced
-- name    : Auto.aux_caseThree.scratch_caseThreeLambdaPlus_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:43:00.977437+00:00
-- url     : https://prove2.me/theorems/b94d25f7-c3c4-5e29-9ca5-b6f2ec2786b8
-- title:
--   aux case Three: scratch case Three Lambda Plus spaced
-- statement:
--   The aux case Three construction uses the scratch case Three Lambda Plus spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12003-L12008
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12003-L12008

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
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThreeLambdaPlus_spaced {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) :
    SpacedSequence (scratch_caseThreeLambdaPlus γ ι i) := by sorry
