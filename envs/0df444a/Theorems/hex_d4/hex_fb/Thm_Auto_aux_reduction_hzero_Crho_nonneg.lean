-- Prove2me | Theorems.hex_d4.hex_fb.Thm_Auto_aux_reduction_hzero_Crho_nonneg
-- name    : Auto.aux_reduction_hzero_Crho_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:06.64113+00:00
-- url     : https://prove2.me/theorems/d4fb7f53-f841-5abd-99b8-8b571a460b8f
-- title:
--   Auto: aux reduction hzero Crho nonneg
-- statement:
--   Nonnegativity of the reduction rho constant for the height-zero wrapper.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4509-L4512
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4509-L4512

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

theorem Auto.aux_reduction_hzero_Crho_nonneg : 0 ≤ C_rhoKernelsReduction := by sorry
