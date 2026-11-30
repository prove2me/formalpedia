-- Prove2me | Theorems.hex_7a.hex_f8.Thm_Auto_aux_reduction_positive_scale_ratio
-- name    : Auto.aux_reduction_positive_scale_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:14.22184+00:00
-- url     : https://prove2.me/theorems/7af80e84-fc7b-4727-9453-8ecaea429304
-- title:
--   Auto: aux reduction positive scale ratio
-- statement:
--   The one-sided scale condition in `increaseDataBracketDomination` gives
--   the dyadic ratio required by the positive-height one-third-loss estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L834-L848
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L834-L848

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

theorem Auto.aux_reduction_positive_scale_ratio (t a : ℝ) (h : ℕ)
    (_ht : 0 ≤ t) (ha : 0 < a) (hta : t ≤ a) :
    t / ((2 : ℝ) ^ h * a) ≤ Real.rpow 2 (-(h : ℝ)) := by sorry
