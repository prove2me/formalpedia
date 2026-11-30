-- Prove2me | Theorems.hex_72.hex_a1.Thm_Auto_aux_secondGaussian_iteratedDeriv_ofReal_at
-- name    : Auto.aux_secondGaussian_iteratedDeriv_ofReal_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:57.585958+00:00
-- url     : https://prove2.me/theorems/72a11377-7504-5b37-998b-d8988dc15b37
-- title:
--   Auto: aux second Gaussian iterated Deriv of Real at
-- statement:
--   For `Auto.secondGaussianEstimate`, iterated derivatives
--    commute with real-to-complex
--   coercion locally at points where the real function is sufficiently smooth.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12850-L12869
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12850-L12869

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

theorem Auto.aux_secondGaussian_iteratedDeriv_ofReal_at (n : ℕ) (f : ℝ → ℝ) (x : ℝ)
    (hf : ContDiffAt ℝ (n + 1) f x) :
    iteratedDeriv n (fun y : ℝ => (f y : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by sorry
