-- Prove2me | Theorems.hex_ba.hex_51.Thm_Auto_aux_reduction_mixed_zero_bound
-- name    : Auto.aux_reduction_mixed_zero_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:00.85813+00:00
-- url     : https://prove2.me/theorems/ba51988e-9169-5c02-bbcc-c24d19e16e22
-- title:
--   Auto: aux reduction mixed zero bound
-- statement:
--   The first mixed coordinate estimate used in the positive-height
--   orientation-zero convolution bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1674-L1732
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1674-L1732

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

theorem Auto.aux_reduction_mixed_zero_bound (w0 w1 lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
      8 *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by sorry
