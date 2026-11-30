-- Prove2me | Theorems.hex_4b.hex_79.Thm_Auto_aux_rho_move_two_pi_out
-- name    : Auto.aux_rho_move_two_pi_out
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:57.496146+00:00
-- url     : https://prove2.me/theorems/4b7914bb-ee65-5797-a60a-69a0a96a8366
-- title:
--   Auto: aux rho move two pi out
-- statement:
--   The Auto construction uses the aux rho move two pi out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L219-L237
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L219-L237

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_rho_move_two_pi_out {A lambda y B : ℝ}
    (hA : 0 ≤ A) (_hlambda : 0 < lambda) (hB : 0 ≤ B) :
    A * min 1 (2 * Real.pi * lambda⁻¹ * |y|) * B ≤
      (2 * Real.pi * A) * min 1 (lambda⁻¹ * |y|) * B := by sorry
