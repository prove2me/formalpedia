-- Prove2me | Theorems.hex_66.hex_93.Thm_Auto_aux_reduction_hzero_u1_per_epsilon
-- name    : Auto.aux_reduction_hzero_u1_per_epsilon
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:23.929583+00:00
-- url     : https://prove2.me/theorems/6693855a-0e97-54e1-8a20-d803adb0d59d
-- title:
--   Auto: aux reduction hzero u1 per epsilon
-- statement:
--   One orientation-one rho-scale contribution is bounded by its active slot.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3865-L3975
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3865-L3975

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

theorem Auto.aux_reduction_hzero_u1_per_epsilon (d t0 t1 w0 w1 : ℝ)
    (hd : 0 < d) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)) ≤
      (2 : ℝ) ^ (7 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by sorry
