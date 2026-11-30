-- Prove2me | Theorems.hex_a3.hex_53.Thm_Auto_aux_gaussianDomination_dyadic_weight_identity
-- name    : Auto.aux_gaussianDomination_dyadic_weight_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:04.319756+00:00
-- url     : https://prove2.me/theorems/a353caaf-5c56-49b0-aea7-d73b1cb72b7a
-- title:
--   Auto: aux gaussian Domination dyadic weight identity
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    is the exponent algebra
--   that identifies the selected dyadic summand.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6486-L6502
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6486-L6502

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

theorem Auto.aux_gaussianDomination_dyadic_weight_identity (N : ℝ) (m : ℕ) :
    Real.rpow 2 N * Real.rpow 2 ((1 - N) * (m : ℝ)) * ((2 : ℝ) ^ m)⁻¹ =
      Real.rpow 2 (-N * ((m : ℝ) - 1)) := by sorry
