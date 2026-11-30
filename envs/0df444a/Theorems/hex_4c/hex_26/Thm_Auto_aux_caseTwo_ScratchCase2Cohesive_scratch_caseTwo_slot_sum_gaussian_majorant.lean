-- Prove2me | Theorems.hex_4c.hex_26.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_slot_sum_gaussian_majorant
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_slot_sum_gaussian_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:59.178367+00:00
-- url     : https://prove2.me/theorems/4c26f353-1d25-50e0-a5fe-ba6dd7f89773
-- title:
--   Scratch Case2 Cohesive: scratch case Two slot sum gaussian majorant
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two slot sum gaussian majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11749-L11816
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11749-L11816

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_slot_sum_gaussian_majorant {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (j : ℤ) (v : RealPlane) :
    ∑ b ∈ ScratchCase2Witness.caseTwoB,
      aux_kernelBracketProduct
        (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ ScratchCase2Witness.caseTwoB,
            aux_dominatingGaussianTerm
              (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i) b m)
              (ScratchCase2Witness.caseTwoOrientation γ i
                (scratch_caseTwoLambda γ ι i) b) j v := by sorry
