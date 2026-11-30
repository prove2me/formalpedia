-- Prove2me | Theorems.hex_62.hex_d7.Thm_Auto_aux_caseOne_sum_fin5
-- name    : Auto.aux_caseOne_sum_fin5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:56:35.463143+00:00
-- url     : https://prove2.me/theorems/62d7258b-263f-5160-b0d4-6a62cf78eb9b
-- title:
--   Auto: aux case One sum fin5
-- statement:
--   The Auto construction uses the aux case One sum fin5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3814-L3817
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3814-L3817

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

theorem Auto.aux_caseOne_sum_fin5 (f : Fin 5 → ℝ) :
    (∑ r : Fin 5, f r) = f 0 + f 1 + f 2 + f 3 + f 4 := by sorry
