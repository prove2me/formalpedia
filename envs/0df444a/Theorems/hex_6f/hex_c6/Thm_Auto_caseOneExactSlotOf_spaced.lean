-- Prove2me | Theorems.hex_6f.hex_c6.Thm_Auto_caseOneExactSlotOf_spaced
-- name    : Auto.caseOneExactSlotOf_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:49:39.635741+00:00
-- url     : https://prove2.me/theorems/6fc6d683-2998-5637-a93c-155cc885c53d
-- title:
--   Auto: case One Exact Slot Of spaced
-- statement:
--   The Auto construction uses the case One Exact Slot Of spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5000-L5036
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5000-L5036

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

theorem Auto.caseOneExactSlotOf_spaced (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ r : Fin 2, SpacedSequence (q.1 r)) (r : Fin 5) :
    ∀ s : Fin 2, SpacedSequence ((caseOneExactSlotOf lam q r).1 s) := by sorry
