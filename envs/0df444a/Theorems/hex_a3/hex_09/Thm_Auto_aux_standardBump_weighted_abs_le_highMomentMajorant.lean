-- Prove2me | Theorems.hex_a3.hex_09.Thm_Auto_aux_standardBump_weighted_abs_le_highMomentMajorant
-- name    : Auto.aux_standardBump_weighted_abs_le_highMomentMajorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:43:15.030818+00:00
-- url     : https://prove2.me/theorems/a3095338-0585-58f6-80c1-8000f5fa7a7e
-- title:
--   Auto: aux standard Bump weighted abs le high Moment Majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this uses the high-product decay with exactly
--   two residual powers to obtain the quantitative polynomial-moment majorant needed at orders
--   greater than two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3401-L3450
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3401-L3450

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_standardBump_weighted_abs_le_highMomentMajorant (N : ℕ) (x : ℝ) :
    |x| ^ N * |standardBump x| ≤
      (3 * (2 : ℝ) ^ (N * (N + 1) / 2 + 2 * (N + 1))) *
        (1 + x ^ 2)⁻¹ := by sorry
