-- Prove2me | Theorems.hex_9e.hex_7e.Thm_Auto_aux_nat_le_two_pow
-- name    : Auto.aux_nat_le_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:11.69996+00:00
-- url     : https://prove2.me/theorems/9e7ee2ca-c909-5c19-8515-e73979e95dcf
-- title:
--   Auto: aux nat le two pow
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this elementary bound turns polynomial
--   degree factors into powers of two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3190-L3196
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3190-L3196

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

theorem Auto.aux_nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by sorry
