-- Prove2me | Theorems.hex_5b.hex_e9.Thm_Auto_aux_standardBump_sinc_shifted_tail_abs_le_one
-- name    : Auto.aux_standardBump_sinc_shifted_tail_abs_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:37.49196+00:00
-- url     : https://prove2.me/theorems/5be95f11-eb77-5860-b7d8-b384ed66ba34
-- title:
--   Auto: aux standard Bump sinc shifted tail abs le one
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   records that every shifted residual sinc product has absolute value at most one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1955-L1962
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1955-L1962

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

theorem Auto.aux_standardBump_sinc_shifted_tail_abs_le_one (r l : ℕ) (x : ℝ) :
    (∏ i ∈ Finset.range l,
      abs (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ (r + i)))) ≤ 1 := by sorry
