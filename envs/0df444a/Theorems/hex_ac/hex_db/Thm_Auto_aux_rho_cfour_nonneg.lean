-- Prove2me | Theorems.hex_ac.hex_db.Thm_Auto_aux_rho_cfour_nonneg
-- name    : Auto.aux_rho_cfour_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:08.57516+00:00
-- url     : https://prove2.me/theorems/acdb22ec-9044-4f97-88d9-d87eb273a8e9
-- title:
--   Auto: aux rho cfour nonneg
-- statement:
--   The Auto construction uses the aux rho cfour nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L145-L153
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L145-L153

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

theorem Auto.aux_rho_cfour_nonneg (N : ℕ) : 0 ≤ C_fourScaleGaussianKernel N := by sorry
