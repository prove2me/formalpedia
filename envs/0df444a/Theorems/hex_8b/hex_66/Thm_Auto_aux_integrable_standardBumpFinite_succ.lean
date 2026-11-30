-- Prove2me | Theorems.hex_8b.hex_66.Thm_Auto_aux_integrable_standardBumpFinite_succ
-- name    : Auto.aux_integrable_standardBumpFinite_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:44.931129+00:00
-- url     : https://prove2.me/theorems/8b6675e6-fa1a-4d7f-a0ca-7ab3f1aff032
-- title:
--   Auto: aux integrable standard Bump Finite succ
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this supplies integrability of every nontrivial finite
--   standard bump for the Fourier inversion argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2804-L2809
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2804-L2809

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

theorem Auto.aux_integrable_standardBumpFinite_succ (n : ℕ) :
    Integrable (standardBumpFinite (n + 1)) := by sorry
