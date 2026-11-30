-- Prove2me | Theorems.hex_51.hex_11.Thm_Auto_aux_caseThree_scratch_caseThreeExactSlotOf_distance_bound
-- name    : Auto.aux_caseThree.scratch_caseThreeExactSlotOf_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:50:43.155573+00:00
-- url     : https://prove2.me/theorems/51114c6a-bef7-591f-9d18-c102ed365c34
-- title:
--   aux case Three: scratch case Three Exact Slot Of distance bound
-- statement:
--   Every exact corrected Case 3 slot has base pair-distance at most `2 Δ`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13211-L13248
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13211-L13248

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

theorem Auto.aux_caseThree.scratch_caseThreeExactSlotOf_distance_bound {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) (e : Fin 2)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (r : Fin 3) :
    sequencePairDistance
      (scratch_caseThreeExactSlotOf
        (scratch_caseThreeLambda (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) e) q r).1 ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by sorry
