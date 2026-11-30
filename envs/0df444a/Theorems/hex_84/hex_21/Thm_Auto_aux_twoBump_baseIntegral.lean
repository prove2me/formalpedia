-- Prove2me | Theorems.hex_84.hex_21.Thm_Auto_aux_twoBump_baseIntegral
-- name    : Auto.aux_twoBump_baseIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:06.158129+00:00
-- url     : https://prove2.me/theorems/84216f94-80e0-5783-a04c-9b52009f4418
-- title:
--   Auto: aux two Bump base Integral
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   computes the mass of the unscaled bracket profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6708-L6712
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6708-L6712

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

theorem Auto.aux_twoBump_baseIntegral (n : ℝ) (hn : 1 < n) :
    ∫ x : ℝ, (1 + |x|) ^ (-n) = 2 / (n - 1) := by sorry
