-- Prove2me | Theorems.hex_a9.hex_2e.Thm_Auto_aux_reduction_fixed_scaling_w0
-- name    : Auto.aux_reduction_fixed_scaling_w0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:29.994441+00:00
-- url     : https://prove2.me/theorems/a92e1ed4-6977-54dd-90e1-5ce179f4a3a2
-- title:
--   Auto: aux reduction fixed scaling w0
-- statement:
--   The reverse form of the fixed `√2` rescaling loss.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1624-L1631
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1624-L1631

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

theorem Auto.aux_reduction_fixed_scaling_w0 (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal (7 / 6 : ℝ) s x ≤
      2 * scaledBracketBumpReal (7 / 6 : ℝ) s (Real.sqrt 2 * x) := by sorry
