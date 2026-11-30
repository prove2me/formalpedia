-- Prove2me | Theorems.hex_68.hex_e9.Thm_Auto_caseOne_within_shift
-- name    : Auto.caseOne_within_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:50:13.04112+00:00
-- url     : https://prove2.me/theorems/68e94d85-33e6-5d11-9dec-85df3fb6c05f
-- title:
--   Auto: case One within shift
-- statement:
--   The Auto construction uses the case One within shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5096-L5101
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5096-L5101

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

theorem Auto.caseOne_within_shift (a : ℤ → ℝ) (ha : SpacedSequence a) (d : ℕ) :
    WithinSequenceDistance a (fun j => a (j + d)) d := by sorry
