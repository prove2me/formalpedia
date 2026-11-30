-- Prove2me | Theorems.hex_66.hex_87.Thm_Auto_aux_reductionSequenceDistance_self_eq_zero
-- name    : Auto.aux_reductionSequenceDistance_self_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:07.358621+00:00
-- url     : https://prove2.me/theorems/66878370-7303-53aa-bbea-95593fcde84d
-- title:
--   Auto: aux reduction Sequence Distance self eq zero
-- statement:
--   The distance from a sequence to itself is zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6291-L6297
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6291-L6297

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

theorem Auto.aux_reductionSequenceDistance_self_eq_zero (a : ℤ → ℝ) :
    SequenceDistance a a = 0 := by sorry
