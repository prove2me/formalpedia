-- Prove2me | Theorems.hex_ba.hex_33.Thm_Auto_aux_secondGaussianQ_eq_gaussianBumpQuotients
-- name    : Auto.aux_secondGaussianQ_eq_gaussianBumpQuotients
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:20.688704+00:00
-- url     : https://prove2.me/theorems/ba3375d2-0c22-459e-89fe-46279af8a5b5
-- title:
--   Auto: aux second Gaussian Q eq gaussian Bump Quotients
-- statement:
--   For `Auto.secondGaussianEstimate`, the first multiplier
--    factor is a difference of
--   two Gaussian bump quotients.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12897-L12907
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12897-L12907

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

theorem Auto.aux_secondGaussianQ_eq_gaussianBumpQuotients (phiHat : ℝ → ℂ) (mu lambda : ℝ)
    (hlambda : lambda ≠ 0) :
    aux_secondGaussianQ phiHat mu lambda =
      (fun xi : ℝ => gaussianBumpQuotient (mu / lambda) phiHat (lambda * xi)) -
        gaussianBumpQuotient mu phiHat := by sorry
