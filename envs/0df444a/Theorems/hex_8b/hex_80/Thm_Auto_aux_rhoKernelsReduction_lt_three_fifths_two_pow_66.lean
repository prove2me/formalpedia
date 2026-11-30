-- Prove2me | Theorems.hex_8b.hex_80.Thm_Auto_aux_rhoKernelsReduction_lt_three_fifths_two_pow_66
-- name    : Auto.aux_rhoKernelsReduction_lt_three_fifths_two_pow_66
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:16.119381+00:00
-- url     : https://prove2.me/theorems/8b8048fd-515f-5520-be52-603605292d48
-- title:
--   Auto: aux rho Kernels Reduction lt three fifths two pow 66
-- statement:
--   The precise fractional power-of-two consequence of the rho-kernel
--   constant estimate used in `constantIncreaseDataBracketDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L589-L594
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L589-L594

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

theorem Auto.aux_rhoKernelsReduction_lt_three_fifths_two_pow_66 :
    C_rhoKernelsReduction < (3 / 5 : ℝ) * (2 : ℝ) ^ (66 : ℕ) := by sorry
