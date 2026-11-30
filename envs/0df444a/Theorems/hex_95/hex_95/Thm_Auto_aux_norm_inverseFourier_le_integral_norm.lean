-- Prove2me | Theorems.hex_95.hex_95.Thm_Auto_aux_norm_inverseFourier_le_integral_norm
-- name    : Auto.aux_norm_inverseFourier_le_integral_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:09:32.4063+00:00
-- url     : https://prove2.me/theorems/9595b612-b5ac-511b-84aa-5a3cfc6829ee
-- title:
--   Auto: aux norm inverse Fourier le integral norm
-- statement:
--   For `Auto.smoothDecay`, this is the elementary $L^1$ bound for
--    an inverse Fourier
--   transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L54-L63
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L54-L63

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

theorem Auto.aux_norm_inverseFourier_le_integral_norm (zeta : ℝ → ℂ) (x : ℝ) :
    ‖FourierTransformInv.fourierInv zeta x‖ ≤ ∫ xi : ℝ, ‖zeta xi‖ := by sorry
