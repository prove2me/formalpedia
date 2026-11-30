-- Prove2me | Theorems.hex_8f.hex_1c.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_rpow
-- name    : Auto.aux_gaussianBumpDecomposition_gaussianDifference_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:28.127126+00:00
-- url     : https://prove2.me/theorems/8f1c140a-870c-58fe-995c-8259a0e09046
-- title:
--   Auto: aux gaussian Bump Decomposition gaussian Difference rpow
-- statement:
--   Auxiliary for gaussianBumpDecomposition: this factors the real power of the Gaussian
--   difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14606-L14630
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14606-L14630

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

theorem Auto.aux_gaussianBumpDecomposition_gaussianDifference_rpow {a b nu x : ℝ}
    (h : 0 ≤ b ^ 2 - a ^ 2) (hnu : nu ≤ 0) :
    (Auto.gaussian (a * x) - Auto.gaussian (b * x)) ^ nu =
      (Auto.gaussian (a * Real.sqrt |nu| * x))⁻¹ *
        (1 - Auto.gaussian (Real.sqrt (b ^ 2 - a ^ 2) * x)) ^ nu := by sorry
