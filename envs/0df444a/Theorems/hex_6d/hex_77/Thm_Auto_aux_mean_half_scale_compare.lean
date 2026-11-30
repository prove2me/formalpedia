-- Prove2me | Theorems.hex_6d.hex_77.Thm_Auto_aux_mean_half_scale_compare
-- name    : Auto.aux_mean_half_scale_compare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:54.051373+00:00
-- url     : https://prove2.me/theorems/6d77f3b2-695d-4a8d-bf2e-84806f5cc113
-- title:
--   Auto: aux mean half scale compare
-- statement:
--   Compare the lower-scale mean-value profile to the upper-scale profile when the scales differ
--   by a factor of two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16084-L16129
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16084-L16129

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

theorem Auto.aux_mean_half_scale_compare (N : ℕ) {lambdaMinus lambdaPlus x y : ℝ}
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hhalf : lambdaPlus = 2 * lambdaMinus) :
    min 1 (2 * Real.pi * lambdaMinus⁻¹ * |y|) *
        (scaledBracketBump N lambdaMinus (x + y) + scaledBracketBump N lambdaMinus x) ≤
      4 * min 1 (2 * Real.pi * lambdaPlus⁻¹ * |y|) *
        (scaledBracketBump N lambdaPlus (x + y) + scaledBracketBump N lambdaPlus x) := by sorry
