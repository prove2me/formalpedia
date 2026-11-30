-- Prove2me | Theorems.hex_a7.hex_89.Thm_Auto_aux_caseOne_move_twoPi_out
-- name    : Auto.aux_caseOne_move_twoPi_out
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:34:11.202456+00:00
-- url     : https://prove2.me/theorems/a7897add-7858-4785-a5b6-92fdcc6dedc3
-- title:
--   Auto: aux case One move two Pi out
-- statement:
--   The Auto construction uses the aux case One move two Pi out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2954-L2973
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2954-L2973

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

theorem Auto.aux_caseOne_move_twoPi_out {A lambda y B : ℝ}
    (hA : 0 ≤ A) (_hlambda : 0 < lambda) (hB : 0 ≤ B) :
    A * min 1 (2 * Real.pi * lambda⁻¹ * |y|) * B ≤
      (2 * Real.pi * A) * min 1 (lambda⁻¹ * |y|) * B := by sorry
