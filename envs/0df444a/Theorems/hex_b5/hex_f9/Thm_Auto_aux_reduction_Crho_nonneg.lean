-- Prove2me | Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg
-- name    : Auto.aux_reduction_Crho_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:25.346137+00:00
-- url     : https://prove2.me/theorems/b5f9b525-65ee-593a-bc6a-d942e4807c89
-- title:
--   Auto: aux reduction Crho nonneg
-- statement:
--   Nonnegativity of the reduction rho constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2491-L2494
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2491-L2494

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

theorem Auto.aux_reduction_Crho_nonneg : 0 ≤ C_rhoKernelsReduction := by sorry
