-- Prove2me | Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
-- name    : Auto.aux_withinSequenceDistance_of_sequenceDistance_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:19:26.087776+00:00
-- url     : https://prove2.me/theorems/c4b994ee-345e-56ae-bf5b-35f0fa62bb46
-- title:
--   Auto: aux within Sequence Distance of sequence Distance le
-- statement:
--   This auxiliary lemma recovers the defining comparison at an arbitrary larger finite
--   distance from the `SequenceDistance` bound.  It is needed to verify the explicit multiset
--   used in the kernel estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L558-L577
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L558-L577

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

theorem Auto.aux_withinSequenceDistance_of_sequenceDistance_le {a b : ℤ → ℝ}
    (ha : SpacedSequence a) {r : ℕ}
    (h : SequenceDistance a b ≤ (r : WithTop ℕ)) : WithinSequenceDistance a b r := by sorry
