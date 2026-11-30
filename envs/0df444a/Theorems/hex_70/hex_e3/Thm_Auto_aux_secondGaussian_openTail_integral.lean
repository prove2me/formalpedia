-- Prove2me | Theorems.hex_70.hex_e3.Thm_Auto_aux_secondGaussian_openTail_integral
-- name    : Auto.aux_secondGaussian_openTail_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:37.710266+00:00
-- url     : https://prove2.me/theorems/70e36e95-052a-4430-a062-b0c79a0e0a1f
-- title:
--   Auto: aux second Gaussian open Tail integral
-- statement:
--   For `Auto.secondGaussianEstimate`, the open quadratic tail
--    has integral four.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13339-L13367
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13339-L13367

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

theorem Auto.aux_secondGaussian_openTail_integral :
    (∫ x : ℝ, if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0) = 4 := by sorry
