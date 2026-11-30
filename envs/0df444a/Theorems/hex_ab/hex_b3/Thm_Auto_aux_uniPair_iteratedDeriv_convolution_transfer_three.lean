-- Prove2me | Theorems.hex_ab.hex_b3.Thm_Auto_aux_uniPair_iteratedDeriv_convolution_transfer_three
-- name    : Auto.aux_uniPair_iteratedDeriv_convolution_transfer_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:54.8591+00:00
-- url     : https://prove2.me/theorems/abb36f8b-7572-4d4c-8ccc-8f8d2a173571
-- title:
--   Auto: aux uni Pair iterated Deriv convolution transfer three
-- statement:
--   The Auto construction uses the aux uni Pair iterated Deriv convolution transfer three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L403-L432
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L403-L432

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

theorem Auto.aux_uniPair_iteratedDeriv_convolution_transfer_three (f : ℝ → ℝ)
    (hfcompact : HasCompactSupport f) (hfsmooth : ContDiff ℝ 3 f) (m : ℕ) (hm : m ≤ 3) :
    iteratedDeriv m (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK) =
      iteratedDeriv m f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK := by sorry
