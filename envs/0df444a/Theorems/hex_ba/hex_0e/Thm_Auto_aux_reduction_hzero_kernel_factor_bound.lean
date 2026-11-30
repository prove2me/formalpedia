-- Prove2me | Theorems.hex_ba.hex_0e.Thm_Auto_aux_reduction_hzero_kernel_factor_bound
-- name    : Auto.aux_reduction_hzero_kernel_factor_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:28.584596+00:00
-- url     : https://prove2.me/theorems/ba0ee488-bd32-40bf-8fe9-497bbad60ec8
-- title:
--   Auto: aux reduction hzero kernel factor bound
-- statement:
--   Lower the kernel bracket exponents in the exact height-zero coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4334-L4389
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4334-L4389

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

theorem Auto.aux_reduction_hzero_kernel_factor_bound
    (q : ReductionScaleTriple a) (j : ℤ) (w1 p : ℝ) :
    scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
        ((W q.orientation (-w1 - p, w1 - p)).1) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
        ((W q.orientation (-w1 - p, w1 - p)).2) ≤
      aux_reduction_hzero_kernel_factor q j w1 p := by sorry
