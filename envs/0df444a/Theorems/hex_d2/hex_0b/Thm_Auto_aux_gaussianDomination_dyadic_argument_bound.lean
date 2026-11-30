-- Prove2me | Theorems.hex_d2.hex_0b.Thm_Auto_aux_gaussianDomination_dyadic_argument_bound
-- name    : Auto.aux_gaussianDomination_dyadic_argument_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:52.658955+00:00
-- url     : https://prove2.me/theorems/d20ba8e7-aa20-52da-a81f-84a573bbf2c6
-- title:
--   Auto: aux gaussian Domination dyadic argument bound
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    puts the argument of the
--   selected rescaled Gaussian in the unit interval.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6509-L6519
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6509-L6519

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

theorem Auto.aux_gaussianDomination_dyadic_argument_bound (s x : ℝ) (hs : 0 < s) (m : ℕ)
    (hy : |s⁻¹ * x| ≤ (2 : ℝ) ^ m) :
    |(((2 : ℝ) ^ m * s)⁻¹ * x)| ≤ 1 := by sorry
