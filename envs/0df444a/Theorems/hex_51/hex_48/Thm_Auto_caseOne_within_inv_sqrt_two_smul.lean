-- Prove2me | Theorems.hex_51.hex_48.Thm_Auto_caseOne_within_inv_sqrt_two_smul
-- name    : Auto.caseOne_within_inv_sqrt_two_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:53.294796+00:00
-- url     : https://prove2.me/theorems/5148cacf-47f1-457f-982d-f26181900a84
-- title:
--   Auto: case One within inv sqrt two smul
-- statement:
--   A scale and its reciprocal-`√2` rescaling are at sequence distance at most one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5069-L5094
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5069-L5094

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

theorem Auto.caseOne_within_inv_sqrt_two_smul (a : ℤ → ℝ) (ha : SpacedSequence a) :
    WithinSequenceDistance a (fun j => (Real.sqrt 2)⁻¹ * a j) 1 := by sorry
