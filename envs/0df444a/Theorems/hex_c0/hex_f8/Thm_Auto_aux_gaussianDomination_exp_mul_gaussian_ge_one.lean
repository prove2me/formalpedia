-- Prove2me | Theorems.hex_c0.hex_f8.Thm_Auto_aux_gaussianDomination_exp_mul_gaussian_ge_one
-- name    : Auto.aux_gaussianDomination_exp_mul_gaussian_ge_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:49:52.710699+00:00
-- url     : https://prove2.me/theorems/c0f89e7d-9a62-5880-b546-057a98094e24
-- title:
--   Auto: aux gaussian Domination exp mul gaussian ge one
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    gives the Gaussian lower
--   bound on the unit interval needed at the selected dyadic scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6449-L6462
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6449-L6462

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

theorem Auto.aux_gaussianDomination_exp_mul_gaussian_ge_one {z : ℝ} (hz : |z| ≤ 1) :
    1 ≤ Real.exp Real.pi * Auto.gaussian z := by sorry
