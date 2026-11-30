-- Prove2me | Theorems.hex_9b.hex_07.Thm_Auto_aux_standardBumpFinite_tendsto_sincProduct
-- name    : Auto.aux_standardBumpFinite_tendsto_sincProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:07:12.294781+00:00
-- url     : https://prove2.me/theorems/9b073d41-beee-57ff-b50d-58df43120ac1
-- title:
--   Auto: aux standard Bump Finite tendsto sinc Product
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   identifies the pointwise limit of the finite standard-bump products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L608-L633
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L608-L633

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

theorem Auto.aux_standardBumpFinite_tendsto_sincProduct (x : ℝ) :
    Tendsto
      (fun n : ℕ => standardBumpFinite n x)
      atTop
      (nhds (aux_intervalIndicatorFourier (3 / 4) x *
        ∏' (i : ℕ), Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))) := by sorry
