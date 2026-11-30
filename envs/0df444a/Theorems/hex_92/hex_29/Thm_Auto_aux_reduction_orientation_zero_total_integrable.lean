-- Prove2me | Theorems.hex_92.hex_29.Thm_Auto_aux_reduction_orientation_zero_total_integrable
-- name    : Auto.aux_reduction_orientation_zero_total_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:20.415731+00:00
-- url     : https://prove2.me/theorems/922957f3-f61c-478d-84ed-e26e0ec675f4
-- title:
--   Auto: aux reduction orientation zero total integrable
-- statement:
--   The combined positive-height orientation-zero post-loss profile is
--   integrable; this is the companion of its explicit integral estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2450-L2488
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2450-L2488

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

theorem Auto.aux_reduction_orientation_zero_total_integrable (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by sorry
