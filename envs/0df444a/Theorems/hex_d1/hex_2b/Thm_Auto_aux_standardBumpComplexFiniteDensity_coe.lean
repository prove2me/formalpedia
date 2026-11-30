-- Prove2me | Theorems.hex_d1.hex_2b.Thm_Auto_aux_standardBumpComplexFiniteDensity_coe
-- name    : Auto.aux_standardBumpComplexFiniteDensity_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:37:26.687727+00:00
-- url     : https://prove2.me/theorems/d12bffa1-6aae-54de-a15a-f7dfa48ed585
-- title:
--   Auto: aux standard Bump Complex Finite Density coe
-- statement:
--   For `Auto.standardBumpProperties`, this identifies the complex
--    finite convolution density
--   with the complexification of the real density, transferring its support and plateau bounds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1617-L1640
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1617-L1640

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

theorem Auto.aux_standardBumpComplexFiniteDensity_coe (n : ℕ) (x : ℝ) :
    aux_standardBumpComplexFiniteDensity n x = (aux_standardBumpFiniteDensity n x : ℂ) := by sorry
