-- Prove2me | Theorems.hex_99.hex_2d.Thm_Auto_aux_caseThree_scratch_caseThree_estimate_from_side_conditions
-- name    : Auto.aux_caseThree.scratch_caseThree_estimate_from_side_conditions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:02:19.177137+00:00
-- url     : https://prove2.me/theorems/992d53e2-8e4f-4157-a028-129375cec252
-- title:
--   aux case Three: scratch case Three estimate from side conditions
-- statement:
--   The aux case Three construction uses the scratch case Three estimate from side conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13910-L14012
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13910-L14012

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

theorem Auto.aux_caseThree.scratch_caseThree_estimate_from_side_conditions {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (hzero : ι.1.1 = 0)
    (hscales : ∀ b ∈ scratch_caseThreeB, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
      SpacedSequence
        (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) b m r))
    (j : ℤ) (v : RealPlane) :
    |nMultiplier γ hkn ι i j v| ≤
      C_gaussDominationCase3 *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ scratch_caseThreeB,
            aux_dominatingGaussianTerm
              (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
                (scratch_caseThreeLambdaPlus γ ι i) b m)
              (scratch_caseThreeOrientation γ i (scratch_caseThreeLambdaMinus γ ι i)
                (scratch_caseThreeLambdaPlus γ ι i) b) j v := by sorry
