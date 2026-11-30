-- Prove2me | Theorems.hex_d2.hex_8f.Thm_Auto_aux_hasCompactSupport_iteratedDeriv
-- name    : Auto.aux_hasCompactSupport_iteratedDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:21:29.186489+00:00
-- url     : https://prove2.me/theorems/d28fb761-0e5e-49e0-bc42-5b1912a840aa
-- title:
--   Auto: aux has Compact Support iterated Deriv
-- statement:
--   For `Auto.smoothDecay`, compact support is preserved under the
--    iterated derivatives
--   appearing in the integration-by-parts estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L28-L35
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L28-L35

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

theorem Auto.aux_hasCompactSupport_iteratedDeriv (zeta : ℝ → ℂ)
    (hzeta : HasCompactSupport zeta) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n zeta) := by sorry
