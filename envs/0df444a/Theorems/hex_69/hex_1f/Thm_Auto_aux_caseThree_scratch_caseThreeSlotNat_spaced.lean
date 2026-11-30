-- Prove2me | Theorems.hex_69.hex_1f.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_spaced
-- name    : Auto.aux_caseThree.scratch_caseThreeSlotNat_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:27:45.435528+00:00
-- url     : https://prove2.me/theorems/691f4b8a-a9ee-5222-a7a7-b8958fc7afe8
-- title:
--   aux case Three: scratch case Three Slot Nat spaced
-- statement:
--   The aux case Three construction uses the scratch case Three Slot Nat spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12800-L12822
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12800-L12822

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

theorem Auto.aux_caseThree.scratch_caseThreeSlotNat_spaced {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (hminus : SpacedSequence lamMinus) (hplus : SpacedSequence lamPlus) (b : ℕ) :
    ∀ r : Fin 2, SpacedSequence ((scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1 r) := by sorry
