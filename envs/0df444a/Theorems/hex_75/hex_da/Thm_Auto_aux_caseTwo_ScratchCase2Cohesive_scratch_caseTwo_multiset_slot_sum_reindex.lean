-- Prove2me | Theorems.hex_75.hex_da.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_multiset_slot_sum_reindex
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_multiset_slot_sum_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:22.105322+00:00
-- url     : https://prove2.me/theorems/75dac461-8b4e-57bd-b642-be2672342299
-- title:
--   Scratch Case2 Cohesive: scratch case Two multiset slot sum reindex
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two multiset slot sum reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11497-L11531
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11497-L11531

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_multiset_slot_sum_reindex {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (j : ℤ) (v : RealPlane) :
    ((aux_hKernelGaussianMultiset γ i).map
      (fun q => ∑ r : Fin 5,
        scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j v r)).sum =
      ∑ b ∈ ScratchCase2Witness.caseTwoB,
        aux_kernelBracketProduct
          (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v := by sorry
