-- Prove2me | Theorems.hex_75.hex_d4.Thm_Auto_aux_reduction_W_zero_coordinates
-- name    : Auto.aux_reduction_W_zero_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:25.653466+00:00
-- url     : https://prove2.me/theorems/75d4ac7a-78df-5ba5-b89d-156f1f116656
-- title:
--   Auto: aux reduction W zero coordinates
-- statement:
--   The identity orientation in the coordinates used for the bracket
--   domination proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L787-L789
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L787-L789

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

theorem Auto.aux_reduction_W_zero_coordinates (w₀ w₁ : ℝ) :
    W 0 (w₀ - w₁, w₀ + w₁) = (w₀ - w₁, w₀ + w₁) := by sorry
