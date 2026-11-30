-- Prove2me | Theorems.hex_b5.hex_5d.Thm_Auto_aux_reductionBase_apply
-- name    : Auto.aux_reductionBase_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:49.734564+00:00
-- url     : https://prove2.me/theorems/b55d05f0-cf04-59a1-be55-3dc8ac693fee
-- title:
--   Auto: aux reduction Base apply
-- statement:
--   Pointwise evaluation of the one-coordinate reduction base kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6087-L6089
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6087-L6089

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

theorem Auto.aux_reductionBase_apply (n : ℕ) (D : ReductionData) (h : ℕ) (j : ℤ)
    (x : RealVector 1 × RealVector 1) :
    aux_reductionBase n D h j x = |reductionNKernel n D h j (x.1 0, x.2 0)| := by sorry

attribute [defeq] Auto.aux_reductionBase_apply
