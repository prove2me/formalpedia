-- Prove2me | Theorems.hex_92.hex_12.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_gaussDominationCase2
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_gaussDominationCase2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:24:55.044496+00:00
-- url     : https://prove2.me/theorems/92123f92-bc65-53f3-a43b-d9c4a9c616aa
-- title:
--   Scratch Case2 Cohesive: scratch gauss Domination Case2
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch gauss Domination Case2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11818-L11951
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11818-L11951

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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_gaussDominationCase2 {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hnegative : ι.1.1 < 0) (_hvertical : ι.1.2 = 0) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase2 := by sorry
