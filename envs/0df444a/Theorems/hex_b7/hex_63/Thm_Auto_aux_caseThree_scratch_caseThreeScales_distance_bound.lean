-- Prove2me | Theorems.hex_b7.hex_63.Thm_Auto_aux_caseThree_scratch_caseThreeScales_distance_bound
-- name    : Auto.aux_caseThree.scratch_caseThreeScales_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:52:31.21115+00:00
-- url     : https://prove2.me/theorems/b7634785-24db-5115-8d8c-073b06a00479
-- title:
--   aux case Three: scratch case Three Scales distance bound
-- statement:
--   The aux case Three construction uses the scratch case Three Scales distance bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13267-L13319
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13267-L13319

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

theorem Auto.aux_caseThree.scratch_caseThreeScales_distance_bound {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) (b : ℕ) (m : Fin 2 → ℕ) :
    sequencePairDistance
      (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
        (scratch_caseThreeLambdaPlus γ ι i) b m) ≤
      (C_gaussianDominationCombinedDistance : WithTop ℕ) *
        ((geometricDelta γ + aux_natPairWeight m : ℕ) : WithTop ℕ) := by sorry
