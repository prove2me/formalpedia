-- Prove2me | Theorems.hex_4a.hex_57.Thm_Auto_aux_gaussianDomination_inv_le_exp_mul_gaussianRescale
-- name    : Auto.aux_gaussianDomination_inv_le_exp_mul_gaussianRescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:54.199128+00:00
-- url     : https://prove2.me/theorems/4a571aca-c0eb-4b02-925b-13d15283eea5
-- title:
--   Auto: aux gaussian Domination inv le exp mul gaussian Rescale
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    turns the unit-interval
--   Gaussian lower bound into a lower bound for a rescaled Gaussian.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6469-L6479
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6469-L6479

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

theorem Auto.aux_gaussianDomination_inv_le_exp_mul_gaussianRescale {t x : ℝ} (ht : 0 < t)
    (habs : |t⁻¹ * x| ≤ 1) :
    t⁻¹ ≤ Real.exp Real.pi * gaussianRescale t x := by sorry
