-- Prove2me | Theorems.hex_7b.hex_cb.Thm_Auto_aux_rhoKernelsReduction_lt_numeric
-- name    : Auto.aux_rhoKernelsReduction_lt_numeric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:10.832135+00:00
-- url     : https://prove2.me/theorems/7bcb479d-06b1-505b-9771-3bf2388fe6fc
-- title:
--   Auto: aux rho Kernels Reduction lt numeric
-- statement:
--   The sharper numerical form of `constantRhoKernelsReduction` needed by the
--   subsequent reduction constants.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L571-L583
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L571-L583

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

theorem Auto.aux_rhoKernelsReduction_lt_numeric :
    C_rhoKernelsReduction < (44114430494276321280 : ℝ) := by sorry
