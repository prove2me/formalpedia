-- Prove2me | Theorems.hex_5f.hex_8e.Thm_Auto_aux_reduction_hzero_u0_base
-- name    : Auto.aux_reduction_hzero_u0_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:31.729298+00:00
-- url     : https://prove2.me/theorems/5f8e7d63-141c-41ce-9dd4-3745b5abaea9
-- title:
--   Auto: aux reduction hzero u0 base
-- statement:
--   The preliminary orientation-zero three-bump integral estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3648-L3811
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3648-L3811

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

theorem Auto.aux_reduction_hzero_u0_base (d t0 t1 w0 w1 : ℝ)
    (hd : 0 < d) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 w1) := by sorry
