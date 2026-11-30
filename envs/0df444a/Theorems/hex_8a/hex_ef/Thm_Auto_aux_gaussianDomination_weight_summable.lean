-- Prove2me | Theorems.hex_8a.hex_ef.Thm_Auto_aux_gaussianDomination_weight_summable
-- name    : Auto.aux_gaussianDomination_weight_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:19.952231+00:00
-- url     : https://prove2.me/theorems/8aef5244-e338-5b23-a284-f85a66727e85
-- title:
--   Auto: aux gaussian Domination weight summable
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    supplies convergence of the
--   Gaussian majorant series.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6379-L6412
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6379-L6412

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

theorem Auto.aux_gaussianDomination_weight_summable (N s x : ℝ) (hN : 1 < N) (hs : 0 < s) :
    Summable (fun m : ℕ =>
      Real.rpow 2 ((1 - N) * (m : ℝ)) * gaussianRescale ((2 : ℝ) ^ m * s) x) := by sorry
