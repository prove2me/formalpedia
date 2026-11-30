-- Prove2me | Theorems.hex_9a.hex_f1.Thm_Auto_aux_caseThree_scratch_caseThreeExactSlotOf_distance_of_bounds
-- name    : Auto.aux_caseThree.scratch_caseThreeExactSlotOf_distance_of_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:49:06.819468+00:00
-- url     : https://prove2.me/theorems/9af185db-2f3a-5fb2-9c15-de502685d242
-- title:
--   aux case Three: scratch case Three Exact Slot Of distance of bounds
-- statement:
--   The corrected Case 3 decoder preserves a common pair-distance bound.  In
--   the orientation-one active branch this uses `(max λ q₀,q₁)`, rather than the
--   Case 2 decoder's padded `q`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13130-L13186
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13130-L13186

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

theorem Auto.aux_caseThree.scratch_caseThreeExactSlotOf_distance_of_bounds
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (R : ℕ)
    (hlamq : ∀ s : Fin 2, SequenceDistance lam (q.1 s) ≤ (R : WithTop ℕ))
    (hqq : SequenceDistance (q.1 0) (q.1 1) ≤ (R : WithTop ℕ)) (r : Fin 3) :
    sequencePairDistance (scratch_caseThreeExactSlotOf lam q r).1 ≤ (R : WithTop ℕ) := by sorry
