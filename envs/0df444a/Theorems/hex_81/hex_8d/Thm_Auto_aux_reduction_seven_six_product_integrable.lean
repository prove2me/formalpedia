-- Prove2me | Theorems.hex_81.hex_8d.Thm_Auto_aux_reduction_seven_six_product_integrable
-- name    : Auto.aux_reduction_seven_six_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:39.748142+00:00
-- url     : https://prove2.me/theorems/818dda8e-9935-5df6-be1d-eee711deb3f5
-- title:
--   Auto: aux reduction seven six product integrable
-- statement:
--   Integrability of two translated reduction-exponent bracket bumps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1579-L1621
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1579-L1621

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

theorem Auto.aux_reduction_seven_six_product_integrable
    (x0 x1 s0 s1 : ℝ) (hs0 : 0 < s0) (hs1 : 0 < s1) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) s0 (x0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) s1 (x1 - p)) := by sorry
