-- Prove2me | Theorems.hex_a7.hex_12.Thm_Auto_aux_twoBump_halfIntegral
-- name    : Auto.aux_twoBump_halfIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:16.539936+00:00
-- url     : https://prove2.me/theorems/a712cdc3-04af-4526-a4dc-804ac6e19a77
-- title:
--   Auto: aux two Bump half Integral
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   evaluates the one-sided integral of the unscaled real-exponent bracket profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6678-L6701
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6678-L6701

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

theorem Auto.aux_twoBump_halfIntegral (n : ℝ) (hn : 1 < n) :
    ∫ x : ℝ in Set.Ioi 0, (1 + x) ^ (-n) = 1 / (n - 1) := by sorry
