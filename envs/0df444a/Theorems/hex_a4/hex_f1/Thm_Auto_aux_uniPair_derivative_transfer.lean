-- Prove2me | Theorems.hex_a4.hex_f1.Thm_Auto_aux_uniPair_derivative_transfer
-- name    : Auto.aux_uniPair_derivative_transfer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:28.150424+00:00
-- url     : https://prove2.me/theorems/a4f14a58-0b68-57ab-bfe1-3597a252c8bc
-- title:
--   Auto: aux uni Pair derivative transfer
-- statement:
--   The Auto construction uses the aux uni Pair derivative transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L396-L401
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L396-L401

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPair_derivative_transfer
    (f : ℝ → ℝ) (hfcompact : HasCompactSupport f) (hfsmooth : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK)
      ((deriv f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK) x) x := by sorry
