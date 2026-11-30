-- Prove2me | Theorems.hex_90.hex_06.Thm_Auto_aux_reduction_hzero_integrand_integrable
-- name    : Auto.aux_reduction_hzero_integrand_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:44.882782+00:00
-- url     : https://prove2.me/theorems/9006dd7d-bde2-4d79-a10d-c959ccac24f3
-- title:
--   Auto: aux reduction hzero integrand integrable
-- statement:
--   Each height-zero reduced-exponent integrand is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4392-L4427
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4392-L4427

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

theorem Auto.aux_reduction_hzero_integrand_integrable (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ) :
    Integrable (fun p : ℝ => aux_reduction_hzero_integrand D q j w0 w1 p) := by sorry
