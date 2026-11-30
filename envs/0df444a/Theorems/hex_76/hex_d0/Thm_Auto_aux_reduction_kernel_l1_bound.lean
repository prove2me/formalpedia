-- Prove2me | Theorems.hex_76.hex_d0.Thm_Auto_aux_reduction_kernel_l1_bound
-- name    : Auto.aux_reduction_kernel_l1_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:43.716134+00:00
-- url     : https://prove2.me/theorems/76d035f5-aaac-5ddd-92f8-397e7bcf60a3
-- title:
--   Auto: aux reduction kernel l1 bound
-- statement:
--   The `80`-bound for the base kernel's `L¹` norm required by `nReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5893-L5922
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5893-L5922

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

theorem Auto.aux_reduction_kernel_l1_bound (D : ReductionData) (j : ℤ) :
    (∫ v : RealPlane, ‖D.kernel j v‖) ≤ 80 := by sorry
