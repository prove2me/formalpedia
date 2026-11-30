-- Prove2me | Theorems.hex_7d.hex_bc.Thm_Auto_aux_reductionGaussianExpansion_weight_split
-- name    : Auto.aux_reductionGaussianExpansion_weight_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:55.672887+00:00
-- url     : https://prove2.me/theorems/7dbcb6de-4a5e-577b-b3b8-2379db01a3bc
-- title:
--   Auto: aux reduction Gaussian Expansion weight split
-- statement:
--   Splits the two-coordinate Gaussian-expansion weight into its one-dimensional
--   dyadic factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5203-L5215
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5203-L5215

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

theorem Auto.aux_reductionGaussianExpansion_weight_split (m : Fin 2 → ℕ) :
    gaussianExpansionWeight m =
      Real.rpow 2 (-((m 0 : ℕ) : ℝ) / 6) *
        Real.rpow 2 (-((m 1 : ℕ) : ℝ) / 6) := by sorry
