-- Prove2me | Theorems.hex_96.hex_45.Thm_Auto_aux_standardBump_eq_sincTprod
-- name    : Auto.aux_standardBump_eq_sincTprod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:08:22.272423+00:00
-- url     : https://prove2.me/theorems/964586ca-eaeb-54fe-adc4-2ca8efe7e7ee
-- title:
--   Auto: aux standard Bump eq sinc Tprod
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   rewrites the `limUnder` definition of the standard bump using the established pointwise product
--   limit.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L641-L647
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L641-L647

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

theorem Auto.aux_standardBump_eq_sincTprod (x : ℝ) :
    standardBump x =
      aux_intervalIndicatorFourier (3 / 4) x *
        ∏' (i : ℕ), Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by sorry
