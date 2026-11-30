-- Prove2me | Theorems.hex_49.hex_08.Thm_Auto_aux_gaussDominationCase2_lt_two_pow_153
-- name    : Auto.aux_gaussDominationCase2_lt_two_pow_153
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:51:59.90606+00:00
-- url     : https://prove2.me/theorems/4908be87-71cf-52e3-9ebf-8fbc1574938b
-- title:
--   Auto: aux gauss Domination Case2 lt two pow 153
-- statement:
--   The Auto construction uses the aux gauss Domination Case2 lt two pow 153 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2538-L2576
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2538-L2576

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

theorem Auto.aux_gaussDominationCase2_lt_two_pow_153 :
    C_gaussDominationCase2 < (2 : ℝ) ^ (153 : ℕ) := by sorry
