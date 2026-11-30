-- Prove2me | Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
-- name    : Auto.aux_standardBumpFinite_eq_sincProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:55:30.305723+00:00
-- url     : https://prove2.me/theorems/b4a8e0ab-3af8-5496-9e70-e88573949407
-- title:
--   Auto: aux standard Bump Finite eq sinc Product
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   rewrites each finite standard-bump product in a form suitable for infinite-product convergence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L474-L483
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L474-L483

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

theorem Auto.aux_standardBumpFinite_eq_sincProduct (l : ℕ) (x : ℝ) :
    standardBumpFinite l x =
      aux_intervalIndicatorFourier (3 / 4) x *
        ∏ i ∈ Finset.range l,
          Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by sorry
