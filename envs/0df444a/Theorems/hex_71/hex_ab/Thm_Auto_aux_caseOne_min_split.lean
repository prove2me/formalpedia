-- Prove2me | Theorems.hex_71.hex_ab.Thm_Auto_aux_caseOne_min_split
-- name    : Auto.aux_caseOne_min_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:45:09.747836+00:00
-- url     : https://prove2.me/theorems/71abd6ed-59dd-5093-b211-5739dd30a9b1
-- title:
--   Auto: aux case One min split
-- statement:
--   Splits the cancellation factor between the two translated horizontal coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4186-L4212
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4186-L4212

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

theorem Auto.aux_caseOne_min_split (lam p w1 : ℝ) (hlam : 0 < lam) :
    min 1 (lam⁻¹ * |p|) ≤
      min 1 ((2 * lam)⁻¹ * |-w1 - p|) +
        min 1 ((2 * lam)⁻¹ * |w1 - p|) := by sorry
