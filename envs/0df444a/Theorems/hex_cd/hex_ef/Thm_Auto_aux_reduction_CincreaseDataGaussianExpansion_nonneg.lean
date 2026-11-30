-- Prove2me | Theorems.hex_cd.hex_ef.Thm_Auto_aux_reduction_CincreaseDataGaussianExpansion_nonneg
-- name    : Auto.aux_reduction_CincreaseDataGaussianExpansion_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:59.11867+00:00
-- url     : https://prove2.me/theorems/cdef5285-3791-5acb-8e7c-8db668b2d37f
-- title:
--   Auto: aux reduction Cincrease Data Gaussian Expansion nonneg
-- statement:
--   Nonnegativity of the constant in the increase-data Gaussian expansion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6119-L6123
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6119-L6123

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

theorem Auto.aux_reduction_CincreaseDataGaussianExpansion_nonneg :
    0 ≤ C_increaseDataGaussianExpansion := by sorry
