-- Prove2me | Theorems.hex_54.hex_e6.Thm_Auto_aux_reduction_two_bump_constant
-- name    : Auto.aux_reduction_two_bump_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:14.664245+00:00
-- url     : https://prove2.me/theorems/54e6e9df-1369-5460-ab8f-8b37512516d7
-- title:
--   Auto: aux reduction two bump constant
-- statement:
--   The numerical two-bump constant needed at the reduction exponent (7/6).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L961-L970
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L961-L970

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

theorem Auto.aux_reduction_two_bump_constant :
    C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) < 2 ^ (6 : ℕ) := by sorry
