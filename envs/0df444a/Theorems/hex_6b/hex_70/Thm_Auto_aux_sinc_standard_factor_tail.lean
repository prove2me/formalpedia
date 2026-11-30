-- Prove2me | Theorems.hex_6b.hex_70.Thm_Auto_aux_sinc_standard_factor_tail
-- name    : Auto.aux_sinc_standard_factor_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:40.036554+00:00
-- url     : https://prove2.me/theorems/6b7003df-dd91-42cb-9d09-5e4d7f690a00
-- title:
--   Auto: aux sinc standard factor tail
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   gives the geometric compact-interval bound for the deviations of the sinc factors from one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L516-L535
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L516-L535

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

theorem Auto.aux_sinc_standard_factor_tail (R : ℝ) (hR : 0 ≤ R) (i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-R) R) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) - 1| ≤
      ((Real.pi / 4) * R) ^ 2 * ((1 / 4 : ℝ) ^ i) := by sorry
