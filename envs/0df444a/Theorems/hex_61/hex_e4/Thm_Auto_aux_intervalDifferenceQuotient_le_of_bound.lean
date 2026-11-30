-- Prove2me | Theorems.hex_61.hex_e4.Thm_Auto_aux_intervalDifferenceQuotient_le_of_bound
-- name    : Auto.aux_intervalDifferenceQuotient_le_of_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:14:58.703283+00:00
-- url     : https://prove2.me/theorems/61e4ac18-7239-5c7d-bf87-a1ec61c54798
-- title:
--   Auto: aux interval Difference Quotient le of bound
-- statement:
--   For `Auto.standardBumpProperties`, this auxiliary turns a
--    uniform bound into the sharp
--   bound for one symmetric interval difference quotient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L943-L955
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L943-L955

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

theorem Auto.aux_intervalDifferenceQuotient_le_of_bound (f : ℝ → ℝ) (A r x : ℝ)
    (hr : 0 < r) (hbound : ∀ z : ℝ, |f z| ≤ A) :
    |(f (x + r) - f (x - r)) / (2 * r)| ≤ A / r := by sorry
