-- Prove2me | Theorems.hex_9e.hex_0f.Thm_Auto_aux_reduction_hzero_bump_le_inv
-- name    : Auto.aux_reduction_hzero_bump_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:54.375708+00:00
-- url     : https://prove2.me/theorems/9e0f8713-aa5d-5e95-9480-60f10e37ee5d
-- title:
--   Auto: aux reduction hzero bump le inv
-- statement:
--   A bracket bump is bounded by the reciprocal of its positive scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3597-L3606
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3597-L3606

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

theorem Auto.aux_reduction_hzero_bump_le_inv (N s x : ℝ) (hN : 0 ≤ N) (hs : 0 < s) :
    scaledBracketBumpReal N s x ≤ s⁻¹ := by sorry
