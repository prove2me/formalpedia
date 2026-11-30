-- Prove2me | Theorems.hex_73.hex_86.Thm_Auto_aux_reduction_hzero_u0_integrable
-- name    : Auto.aux_reduction_hzero_u0_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:44.875229+00:00
-- url     : https://prove2.me/theorems/73865890-6dab-53fb-b5f5-8f91f46798ac
-- title:
--   Auto: aux reduction hzero u0 integrable
-- statement:
--   Integrability of an orientation-zero height-zero three-bump majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3988-L4036
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3988-L4036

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

theorem Auto.aux_reduction_hzero_u0_integrable (d t0 t1 w0 w1 : ℝ)
    (hd : 0 < d) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) := by sorry
