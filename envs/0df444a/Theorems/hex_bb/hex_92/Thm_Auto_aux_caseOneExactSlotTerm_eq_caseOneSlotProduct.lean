-- Prove2me | Theorems.hex_bb.hex_92.Thm_Auto_aux_caseOneExactSlotTerm_eq_caseOneSlotProduct
-- name    : Auto.aux_caseOneExactSlotTerm_eq_caseOneSlotProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:44.669378+00:00
-- url     : https://prove2.me/theorems/bb921db6-d7c2-54a7-b1ed-2b7c72913a8f
-- title:
--   Auto: aux case One Exact Slot Term eq case One Slot Product
-- statement:
--   The Auto construction uses the aux case One Exact Slot Term eq case One Slot Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7421-L7426
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7421-L7426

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

theorem Auto.aux_caseOneExactSlotTerm_eq_caseOneSlotProduct
    (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane) (r : Fin 5) :
    aux_caseOneExactSlotTerm lam q j v r =
      aux_caseOneSlotProduct j v (caseOneExactSlotOf lam q r) := by sorry
