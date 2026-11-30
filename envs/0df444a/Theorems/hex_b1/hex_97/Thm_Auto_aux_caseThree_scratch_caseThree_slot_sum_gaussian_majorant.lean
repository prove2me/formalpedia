-- Prove2me | Theorems.hex_b1.hex_97.Thm_Auto_aux_caseThree_scratch_caseThree_slot_sum_gaussian_majorant
-- name    : Auto.aux_caseThree.scratch_caseThree_slot_sum_gaussian_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:01:52.802135+00:00
-- url     : https://prove2.me/theorems/b1977a49-7e7b-402d-a5db-af68e6a515b4
-- title:
--   aux case Three: scratch case Three slot sum gaussian majorant
-- statement:
--   The aux case Three construction uses the scratch case Three slot sum gaussian majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13843-L13908
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13843-L13908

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

theorem Auto.aux_caseThree.scratch_caseThree_slot_sum_gaussian_majorant {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (hminus : SpacedSequence lamMinus) (hplus : SpacedSequence lamPlus)
    (j : ℤ) (v : RealPlane) :
    ∑ b ∈ scratch_caseThreeB,
      aux_kernelBracketProduct
        (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ scratch_caseThreeB,
            aux_dominatingGaussianTerm
              (scratch_caseThreeScales γ i lamMinus lamPlus b m)
              (scratch_caseThreeOrientation γ i lamMinus lamPlus b) j v := by sorry
