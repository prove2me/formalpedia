-- Prove2me | Theorems.hex_72.hex_b6.Thm_Auto_aux_fourier_standardBumpFinite_succ_eq_density
-- name    : Auto.aux_fourier_standardBumpFinite_succ_eq_density
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:27.068872+00:00
-- url     : https://prove2.me/theorems/72b64dfe-d813-44ec-8782-21a451157158
-- title:
--   Auto: aux fourier standard Bump Finite succ eq density
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this uses Fourier inversion and evenness to identify the
--   forward Fourier transform of a nontrivial finite bump with its finite physical-side density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2816-L2847
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2816-L2847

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

theorem Auto.aux_fourier_standardBumpFinite_succ_eq_density (n : ℕ) (x : ℝ) :
    𝓕 (fun y : ℝ => (standardBumpFinite (n + 1) y : ℂ)) x =
      (aux_standardBumpFiniteDensity (n + 1) x : ℂ) := by sorry
