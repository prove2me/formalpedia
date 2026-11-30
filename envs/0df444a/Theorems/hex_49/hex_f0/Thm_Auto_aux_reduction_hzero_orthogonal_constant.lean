-- Prove2me | Theorems.hex_49.hex_f0.Thm_Auto_aux_reduction_hzero_orthogonal_constant
-- name    : Auto.aux_reduction_hzero_orthogonal_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:23.86379+00:00
-- url     : https://prove2.me/theorems/49f04d64-e14c-4a3a-89cb-db9f69e31082
-- title:
--   Auto: aux reduction hzero orthogonal constant
-- statement:
--   Numerical bound for the orthogonal-decay constant in the height-zero split.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3379-L3402
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3379-L3402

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

theorem Auto.aux_reduction_hzero_orthogonal_constant :
    max (Real.rpow (2 * Real.sqrt 2) (7 / 6 : ℝ))
      (Real.rpow (2 * Real.sqrt 2) (7 / 6 : ℝ)) ≤ 4 := by sorry
