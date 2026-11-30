-- Prove2me | Theorems.hex_64.hex_fb.Thm_Auto_aux_reduction_hzero_integrand_factor
-- name    : Auto.aux_reduction_hzero_integrand_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:49.3899+00:00
-- url     : https://prove2.me/theorems/64fb499c-5fc5-51bb-b4eb-d596f79592f1
-- title:
--   Auto: aux reduction hzero integrand factor
-- statement:
--   Factor the height-zero integrand into the rho and kernel contributions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4323-L4331
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4323-L4331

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

theorem Auto.aux_reduction_hzero_integrand_factor (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 p : ℝ) :
    aux_reduction_hzero_integrand D q j w0 w1 p =
      (scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) +
        scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p)) *
        aux_reduction_hzero_kernel_factor q j w1 p := by sorry
