-- Prove2me | Theorems.hex_d9.hex_b1.Thm_Auto_aux_reduction_two_bump_seven_six
-- name    : Auto.aux_reduction_two_bump_seven_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:29.471363+00:00
-- url     : https://prove2.me/theorems/d9b13898-504a-4417-abcd-b6eef6f44933
-- title:
--   Auto: aux reduction two bump seven six
-- statement:
--   The reduction-exponent two-bump convolution estimate in a symmetric
--   max-scale form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1523-L1564
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1523-L1564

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

theorem Auto.aux_reduction_two_bump_seven_six (x0 x1 t0 t1 : ℝ)
    (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (x0 - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (x1 - p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (x0 - x1) := by sorry
