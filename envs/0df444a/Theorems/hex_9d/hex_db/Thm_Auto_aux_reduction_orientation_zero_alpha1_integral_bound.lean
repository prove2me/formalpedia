-- Prove2me | Theorems.hex_9d.hex_db.Thm_Auto_aux_reduction_orientation_zero_alpha1_integral_bound
-- name    : Auto.aux_reduction_orientation_zero_alpha1_integral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:31.796166+00:00
-- url     : https://prove2.me/theorems/9ddb7866-6cc6-5f63-8761-a12887b980a5
-- title:
--   Auto: aux reduction orientation zero alpha1 integral bound
-- statement:
--   The translated positive-height orientation-zero post-loss contribution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1974-L2158
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1974-L2158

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

theorem Auto.aux_reduction_orientation_zero_alpha1_integral_bound (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (ht0lam : t0 ≤ lam) (ht1lam : t1 ≤ lam) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by sorry
