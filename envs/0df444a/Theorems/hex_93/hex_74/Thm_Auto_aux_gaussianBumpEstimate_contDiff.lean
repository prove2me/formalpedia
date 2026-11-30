-- Prove2me | Theorems.hex_93.hex_74.Thm_Auto_aux_gaussianBumpEstimate_contDiff
-- name    : Auto.aux_gaussianBumpEstimate_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:00:41.087742+00:00
-- url     : https://prove2.me/theorems/93743e8b-0c54-56c5-9084-bf4d55c261a3
-- title:
--   Auto: aux gaussian Bump Estimate cont Diff
-- statement:
--   For `Auto.gaussianBumpEstimate`, the quotient in
--   `Auto.gaussianBumpQuotient` is as smooth as its bump factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10693-L10699
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10693-L10699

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

theorem Auto.aux_gaussianBumpEstimate_contDiff (N : ℕ) (mu : ℝ) (phiHat : ℝ → ℂ)
    (hphi : ContDiff ℝ N phiHat) :
    ContDiff ℝ N (gaussianBumpQuotient mu phiHat) := by sorry
