-- Prove2me | Theorems.hex_b0.hex_c4.Thm_Auto_aux_fourierPhase_contDiff
-- name    : Auto.aux_fourierPhase_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:52:27.796108+00:00
-- url     : https://prove2.me/theorems/b0c45344-b665-5540-b46f-31b37b20a380
-- title:
--   Auto: aux fourier Phase cont Diff
-- statement:
--   For `Auto.meanValueBumpEstimate`, this gives the smoothness of
--    the Fourier phase
--   used in the proof of `meanValueBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4803-L4815
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4803-L4815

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

theorem Auto.aux_fourierPhase_contDiff (N : ℕ) (y : ℝ) :
    ContDiff ℝ N (fun t : ℝ => (Real.fourierChar (t * y)).1) := by sorry
