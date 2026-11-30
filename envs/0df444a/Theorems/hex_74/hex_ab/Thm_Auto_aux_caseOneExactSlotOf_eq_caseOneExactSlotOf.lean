-- Prove2me | Theorems.hex_74.hex_ab.Thm_Auto_aux_caseOneExactSlotOf_eq_caseOneExactSlotOf
-- name    : Auto.aux_caseOneExactSlotOf_eq_caseOneExactSlotOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:28:34.073294+00:00
-- url     : https://prove2.me/theorems/74abdb6c-d78b-403a-ae3f-7c5fd51a33a5
-- title:
--   Auto: aux case One Exact Slot Of eq case One Exact Slot Of
-- statement:
--   The Auto construction uses the aux case One Exact Slot Of eq case One Exact Slot Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7414-L7419
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7414-L7419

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

theorem Auto.aux_caseOneExactSlotOf_eq_caseOneExactSlotOf
    (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (r : Fin 5) :
    aux_caseOneExactSlotOf lam q r = caseOneExactSlotOf lam q r := by sorry
