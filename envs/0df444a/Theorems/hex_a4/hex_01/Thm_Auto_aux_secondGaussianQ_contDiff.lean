-- Prove2me | Theorems.hex_a4.hex_01.Thm_Auto_aux_secondGaussianQ_contDiff
-- name    : Auto.aux_secondGaussianQ_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:50:58.95085+00:00
-- url     : https://prove2.me/theorems/a4019da9-e26c-5657-b01f-bad44cc8137b
-- title:
--   Auto: aux second Gaussian Q cont Diff
-- statement:
--   For `Auto.secondGaussianEstimate`, the first multiplier
--    factor has the required
--   finite smoothness.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12914-L12925
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12914-L12925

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

theorem Auto.aux_secondGaussianQ_contDiff (N : ℕ) (phiHat : ℝ → ℂ) (mu lambda : ℝ)
    (hphi : ContDiff ℝ N phiHat) :
    ContDiff ℝ N (aux_secondGaussianQ phiHat mu lambda) := by sorry
