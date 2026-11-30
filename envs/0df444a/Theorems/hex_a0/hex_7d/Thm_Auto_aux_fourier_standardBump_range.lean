-- Prove2me | Theorems.hex_a0.hex_7d.Thm_Auto_aux_fourier_standardBump_range
-- name    : Auto.aux_fourier_standardBump_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:15:10.749781+00:00
-- url     : https://prove2.me/theorems/a07db3fd-b4f2-5d82-8766-35cc8ac9f69a
-- title:
--   Auto: aux fourier standard Bump range
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this transfers the finite density bounds to show that the
--   limiting Fourier transform is real-valued and lies in $[0,1]$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2953-L2981
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2953-L2981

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

theorem Auto.aux_fourier_standardBump_range (xi : ℝ) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = r := by sorry
