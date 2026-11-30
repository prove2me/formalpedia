-- Prove2me | Theorems.hex_6f.hex_95.Thm_Auto_aux_reduction_hzero_mixed_zero
-- name    : Auto.aux_reduction_hzero_mixed_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:00.037445+00:00
-- url     : https://prove2.me/theorems/6f950812-8086-507a-82e2-924ae8181542
-- title:
--   Auto: aux reduction hzero mixed zero
-- statement:
--   The first mixed-coordinate bracket product is controlled by two slot products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3405-L3489
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3405-L3489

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

theorem Auto.aux_reduction_hzero_mixed_zero (s t w0 w1 : ℝ) (hs : 0 < s) (ht : 0 < t) :
    scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
      8 *
        (scaledBracketBumpReal (7 / 6 : ℝ) s (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by sorry
