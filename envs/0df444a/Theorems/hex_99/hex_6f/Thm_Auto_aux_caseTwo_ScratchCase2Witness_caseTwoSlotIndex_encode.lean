-- Prove2me | Theorems.hex_99.hex_6f.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotIndex_encode
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotIndex_encode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:03:03.288177+00:00
-- url     : https://prove2.me/theorems/996f99eb-f6ce-5f44-bcce-65c3e03dddf2
-- title:
--   Scratch Case2 Witness: case Two Slot Index encode
-- statement:
--   The Scratch Case2 Witness construction uses the case Two Slot Index encode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10384-L10387
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10384-L10387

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
open Auto.aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotIndex_encode (k : Fin 6) (r : Fin 5) :
    caseTwoSlotIndex (k.1 * 5 + r.1) = (k, r) := by sorry
