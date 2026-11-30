-- Prove2me | Theorems.hex_79.hex_fb.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_pos
-- name    : Auto.aux_gaussianBumpDecomposition_gaussianDifference_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:15.238731+00:00
-- url     : https://prove2.me/theorems/79fb7c08-2c8f-58be-a2c7-7be312f8411d
-- title:
--   Auto: aux gaussian Bump Decomposition gaussian Difference pos
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the Gaussian difference is positive away from zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14294-L14306
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14294-L14306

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

theorem Auto.aux_gaussianBumpDecomposition_gaussianDifference_pos {a b x : ℝ} (ha : 0 < a)
    (hab : 2 * a ≤ b) (hx : x ≠ 0) :
    0 < Auto.gaussian (a * x) - Auto.gaussian (b * x) := by sorry
