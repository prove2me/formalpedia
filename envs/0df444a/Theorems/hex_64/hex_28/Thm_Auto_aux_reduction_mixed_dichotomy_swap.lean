-- Prove2me | Theorems.hex_64.hex_28.Thm_Auto_aux_reduction_mixed_dichotomy_swap
-- name    : Auto.aux_reduction_mixed_dichotomy_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:49.594476+00:00
-- url     : https://prove2.me/theorems/64280ffc-701b-5d71-af32-3f7f0fa7dd17
-- title:
--   Auto: aux reduction mixed dichotomy swap
-- statement:
--   The Auto construction uses the aux reduction mixed dichotomy swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1654-L1661
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1654-L1661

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

theorem Auto.aux_reduction_mixed_dichotomy_swap (w0 w1 : ℝ) :
    |Real.sqrt 2 * w0| ≤ 3 * |w0 + w1| ∨
      |w0 - w1| ≤ 3 * |w1| := by sorry
