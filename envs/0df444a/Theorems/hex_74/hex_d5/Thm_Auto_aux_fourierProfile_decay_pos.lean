-- Prove2me | Theorems.hex_74.hex_d5.Thm_Auto_aux_fourierProfile_decay_pos
-- name    : Auto.aux_fourierProfile_decay_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:08.81833+00:00
-- url     : https://prove2.me/theorems/74d5f743-c0d3-5ad4-bbb4-65eb94564d37
-- title:
--   Auto: aux fourier Profile decay pos
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   turns a uniform compactly-supported Fourier derivative profile into the pointwise inverse-Fourier
--   decay needed for the physical derivative estimate at positive order.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5555-L5656
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5555-L5656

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

theorem Auto.aux_fourierProfile_decay_pos (N : ℕ) (hN : 1 ≤ N) (g : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hg : ContDiff ℝ N g)
    (hsupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 1)
    (hprofile : ∀ k : ℕ, k ≤ N → ∀ xi : ℝ,
      ‖iteratedDeriv k g xi‖ ≤ B) (x : ℝ) :
    ‖FourierTransformInv.fourierInv g x‖ ≤
      (2 : ℝ) ^ (N + 2) * B * bracketBump x ^ N := by sorry
