-- Prove2me | Theorems.hex_80.hex_9b.Thm_Auto_aux_reduction_min_one_subadd
-- name    : Auto.aux_reduction_min_one_subadd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:54.697031+00:00
-- url     : https://prove2.me/theorems/809b7482-f0fd-56aa-b049-d3ddcb429559
-- title:
--   Auto: aux reduction min one subadd
-- statement:
--   Splitting a truncated factor over two nonnegative summands.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1022-L1039
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1022-L1039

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

theorem Auto.aux_reduction_min_one_subadd (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by sorry
