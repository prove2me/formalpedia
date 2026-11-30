-- Prove2me | Theorems.hex_d1.hex_1d.Thm_Auto_aux_caseThree_scratch_gaussDominationCase3
-- name    : Auto.aux_caseThree.scratch_gaussDominationCase3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:06:04.87696+00:00
-- url     : https://prove2.me/theorems/d11d0d8d-e764-5eae-8b99-5033261b6f24
-- title:
--   aux case Three: scratch gauss Domination Case3
-- statement:
--   The aux case Three construction uses the scratch gauss Domination Case3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14105-L14111
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14105-L14111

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
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_gaussDominationCase3 {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hzero : ι.1.1 = 0)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by sorry
