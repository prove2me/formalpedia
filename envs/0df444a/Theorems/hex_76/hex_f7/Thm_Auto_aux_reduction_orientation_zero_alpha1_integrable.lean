-- Prove2me | Theorems.hex_76.hex_f7.Thm_Auto_aux_reduction_orientation_zero_alpha1_integrable
-- name    : Auto.aux_reduction_orientation_zero_alpha1_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:37.413995+00:00
-- url     : https://prove2.me/theorems/76f7c8cc-e5bb-45e5-83c8-68c8fb3f6deb
-- title:
--   Auto: aux reduction orientation zero alpha1 integrable
-- statement:
--   Integrability needed to split the two positive-height orientation-zero
--   rho contributions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1803-L1868
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1803-L1868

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

theorem Auto.aux_reduction_orientation_zero_alpha1_integrable (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by sorry
