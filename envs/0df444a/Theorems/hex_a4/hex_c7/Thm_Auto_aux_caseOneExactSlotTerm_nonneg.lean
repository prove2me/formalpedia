-- Prove2me | Theorems.hex_a4.hex_c7.Thm_Auto_aux_caseOneExactSlotTerm_nonneg
-- name    : Auto.aux_caseOneExactSlotTerm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:23:02.0252+00:00
-- url     : https://prove2.me/theorems/a4c782d3-9ced-5d10-9b04-654ec0545336
-- title:
--   Auto: aux case One Exact Slot Term nonneg
-- statement:
--   The Auto construction uses the aux case One Exact Slot Term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3848-L3856
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3848-L3856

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

theorem Auto.aux_caseOneExactSlotTerm_nonneg (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (r : Fin 5) :
    0 ≤ aux_caseOneExactSlotTerm lam q j v r := by sorry
