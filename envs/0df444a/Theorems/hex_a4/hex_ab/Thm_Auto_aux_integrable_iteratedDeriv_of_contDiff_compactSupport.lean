-- Prove2me | Theorems.hex_a4.hex_ab.Thm_Auto_aux_integrable_iteratedDeriv_of_contDiff_compactSupport
-- name    : Auto.aux_integrable_iteratedDeriv_of_contDiff_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:27.137187+00:00
-- url     : https://prove2.me/theorems/a4ab83b3-0f85-513c-9c4a-d2880b831396
-- title:
--   Auto: aux integrable iterated Deriv of cont Diff compact Support
-- statement:
--   For `Auto.smoothDecay`, a continuous iterated derivative with
--    compact support is
--   integrable.  This supplies the hypotheses for Fourier integration by parts.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L42-L47
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L42-L47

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

theorem Auto.aux_integrable_iteratedDeriv_of_contDiff_compactSupport
    (N n : ℕ) (zeta : ℝ → ℂ) (hzeta : ContDiff ℝ N zeta)
    (hzetaSupport : HasCompactSupport zeta) (hn : n ≤ N) :
    Integrable (iteratedDeriv n zeta) := by sorry
