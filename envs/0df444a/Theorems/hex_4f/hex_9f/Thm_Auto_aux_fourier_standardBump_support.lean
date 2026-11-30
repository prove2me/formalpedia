-- Prove2me | Theorems.hex_4f.hex_9f.Thm_Auto_aux_fourier_standardBump_support
-- name    : Auto.aux_fourier_standardBump_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:28.169774+00:00
-- url     : https://prove2.me/theorems/4f9fc20e-8b85-5c59-91ad-1865556c6b73
-- title:
--   Auto: aux fourier standard Bump support
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this transfers the finite support bounds to the limiting
--   Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2988-L3005
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2988-L3005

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

theorem Auto.aux_fourier_standardBump_support :
    Function.support (𝓕 (fun x : ℝ => (standardBump x : ℂ))) ⊆ Set.Icc (-1 : ℝ) 1 := by sorry
