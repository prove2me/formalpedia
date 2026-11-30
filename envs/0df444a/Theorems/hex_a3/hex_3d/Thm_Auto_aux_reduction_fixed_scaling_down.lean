-- Prove2me | Theorems.hex_a3.hex_3d.Thm_Auto_aux_reduction_fixed_scaling_down
-- name    : Auto.aux_reduction_fixed_scaling_down
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:54.918489+00:00
-- url     : https://prove2.me/theorems/a33de23e-0dd3-55af-83e2-54e85c68e0f1
-- title:
--   Auto: aux reduction fixed scaling down
-- statement:
--   The fixed √2 rescaling loss for the (7/6)-bracket bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L973-L1002
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L973-L1002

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

theorem Auto.aux_reduction_fixed_scaling_down (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal (7 / 6 : ℝ) s (x / Real.sqrt 2) ≤
      2 * scaledBracketBumpReal (7 / 6 : ℝ) s x := by sorry
