-- Prove2me | Theorems.hex_a8.hex_0a.Thm_Auto_aux_caseThree_scratch_caseThree_slot_gaussian_majorant
-- name    : Auto.aux_caseThree.scratch_caseThree_slot_gaussian_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:01:40.69957+00:00
-- url     : https://prove2.me/theorems/a80ab17a-4f87-4645-8e1b-65c13ff7f564
-- title:
--   aux case Three: scratch case Three slot gaussian majorant
-- statement:
--   The aux case Three construction uses the scratch case Three slot gaussian majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13704-L13841
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13704-L13841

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

theorem Auto.aux_caseThree.scratch_caseThree_slot_gaussian_majorant
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    aux_kernelBracketProduct (p, u) j v ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          aux_dominatingGaussianTerm
            (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by sorry
