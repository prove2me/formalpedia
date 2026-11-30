-- Prove2me | Theorems.hex_7e.hex_4b.Thm_Auto_aux_reduction_hzero_u1_integrable
-- name    : Auto.aux_reduction_hzero_u1_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:47.133139+00:00
-- url     : https://prove2.me/theorems/7e4bc7ca-498e-59e3-b93b-aca810a5ef08
-- title:
--   Auto: aux reduction hzero u1 integrable
-- statement:
--   Integrability of an orientation-one height-zero three-bump majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4039-L4091
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4039-L4091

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

theorem Auto.aux_reduction_hzero_u1_integrable (d t0 t1 w0 w1 : ℝ)
    (hd : 0 < d) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)) := by sorry
