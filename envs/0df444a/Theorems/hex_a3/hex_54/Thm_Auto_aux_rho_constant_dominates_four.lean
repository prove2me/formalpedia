-- Prove2me | Theorems.hex_a3.hex_54.Thm_Auto_aux_rho_constant_dominates_four
-- name    : Auto.aux_rho_constant_dominates_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:14.353135+00:00
-- url     : https://prove2.me/theorems/a3544325-c72f-501c-9324-fe81a0d58fa8
-- title:
--   Auto: aux rho constant dominates four
-- statement:
--   The Auto construction uses the aux rho constant dominates four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L255-L266
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L255-L266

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

theorem Auto.aux_rho_constant_dominates_four :
    (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 ≤ C_rhoKernelsReduction := by sorry
