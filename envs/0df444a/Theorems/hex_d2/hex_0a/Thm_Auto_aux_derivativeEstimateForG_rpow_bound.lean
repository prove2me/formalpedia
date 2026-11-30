-- Prove2me | Theorems.hex_d2.hex_0a.Thm_Auto_aux_derivativeEstimateForG_rpow_bound
-- name    : Auto.aux_derivativeEstimateForG_rpow_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:55.301417+00:00
-- url     : https://prove2.me/theorems/d20a56ac-106e-4810-9cae-bf6d984354fd
-- title:
--   Auto: aux derivative Estimate For G rpow bound
-- statement:
--   For `derivativeEstimateForG`, this compares the real-power factor in the derivative
--   formula with its value at the endpoint $e^{-3\pi/16}$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11251-L11278
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11251-L11278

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

theorem Auto.aux_derivativeEstimateForG_rpow_bound {N : ℕ} {nu x : ℝ}
    (hnu : -1 ≤ nu) (hnu0 : nu ≤ 0)
    (hxa : x ≤ Real.exp (-3 * Real.pi / 16)) :
    (1 - x) ^ (nu - (N : ℝ)) ≤
      (1 - Real.exp (-3 * Real.pi / 16)) ^ (-((N + 1 : ℕ) : ℝ)) := by sorry
