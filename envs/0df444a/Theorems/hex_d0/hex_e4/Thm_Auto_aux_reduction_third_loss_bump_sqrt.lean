-- Prove2me | Theorems.hex_d0.hex_e4.Thm_Auto_aux_reduction_third_loss_bump_sqrt
-- name    : Auto.aux_reduction_third_loss_bump_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:44.778127+00:00
-- url     : https://prove2.me/theorems/d0e48fb0-af09-5c18-a5dd-8918c8d8abcc
-- title:
--   Auto: aux reduction third loss bump sqrt
-- statement:
--   The orientation-one version of the one-third bracket loss.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L929-L958
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L929-L958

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

theorem Auto.aux_reduction_third_loss_bump_sqrt (t p : ℝ) (ht : 0 < t) :
    Real.rpow (1 + t⁻¹ * |p|) (1 / 3 : ℝ) *
      scaledBracketBumpReal (3 / 2 : ℝ) t (-Real.sqrt 2 * p) ≤
    scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * p) := by sorry
