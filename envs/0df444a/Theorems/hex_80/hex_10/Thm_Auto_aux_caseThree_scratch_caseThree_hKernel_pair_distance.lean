-- Prove2me | Theorems.hex_80.hex_10.Thm_Auto_aux_caseThree_scratch_caseThree_hKernel_pair_distance
-- name    : Auto.aux_caseThree.scratch_caseThree_hKernel_pair_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:50:30.847129+00:00
-- url     : https://prove2.me/theorems/8010e9f2-b5e3-5e7b-a2d5-5d2e4bbfa87c
-- title:
--   aux case Three: scratch case Three h Kernel pair distance
-- statement:
--   The aux case Three construction uses the scratch case Three h Kernel pair distance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13188-L13208
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13188-L13208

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

theorem Auto.aux_caseThree.scratch_caseThree_hKernel_pair_distance {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) :
    SequenceDistance (q.1 0) (q.1 1) ≤
      ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by sorry
