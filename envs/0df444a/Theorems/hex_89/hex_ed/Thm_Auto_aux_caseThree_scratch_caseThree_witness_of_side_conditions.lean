-- Prove2me | Theorems.hex_89.hex_ed.Thm_Auto_aux_caseThree_scratch_caseThree_witness_of_side_conditions
-- name    : Auto.aux_caseThree.scratch_caseThree_witness_of_side_conditions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:02:00.400688+00:00
-- url     : https://prove2.me/theorems/89edbed6-6fb7-5c0c-b516-d3cb6a890a46
-- title:
--   aux case Three: scratch case Three witness of side conditions
-- statement:
--   All analytic Case-3 fields, parametrized only by the finite decoder's
--   cardinality and distance side conditions.  Once the global cardinality cap is
--   raised to the honest value 36, this instantiates directly.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14019-L14068
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14019-L14068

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

theorem Auto.aux_caseThree.scratch_caseThree_witness_of_side_conditions {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (hzero : ι.1.1 = 0)
    (hcard : scratch_caseThreeB.card ≤ C_gaussianDominationCombinedCard)
    (hscales : ∀ b ∈ scratch_caseThreeB, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
      SpacedSequence
        (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) b m r))
    (hdistance : ∀ b ∈ scratch_caseThreeB, ∀ m : Fin 2 → ℕ,
      sequencePairDistance
        (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) b m) ≤
        (C_gaussianDominationCombinedDistance : WithTop ℕ) *
          ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ)) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by sorry
