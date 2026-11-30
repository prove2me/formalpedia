-- Prove2me | Theorems.hex_be.hex_36.Thm_Auto_aux_rho_cmean_nonneg
-- name    : Auto.aux_rho_cmean_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:56.835435+00:00
-- url     : https://prove2.me/theorems/be36c57f-ab0d-41b3-becc-26e7f797d4dc
-- title:
--   Auto: aux rho cmean nonneg
-- statement:
--   The Auto construction uses the aux rho cmean nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L124-L143
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L124-L143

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

theorem Auto.aux_rho_cmean_nonneg (N : ℕ) : 0 ≤ C_meanFourScaleGaussianKernel N := by sorry
