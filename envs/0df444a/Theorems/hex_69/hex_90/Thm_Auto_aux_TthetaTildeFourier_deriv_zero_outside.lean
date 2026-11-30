-- Prove2me | Theorems.hex_69.hex_90.Thm_Auto_aux_TthetaTildeFourier_deriv_zero_outside
-- name    : Auto.aux_TthetaTildeFourier_deriv_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:31.3662+00:00
-- url     : https://prove2.me/theorems/69901e31-800b-5fb3-8f8a-92f6d7f95edf
-- title:
--   Auto: aux Ttheta Tilde Fourier deriv zero outside
-- statement:
--   The Auto construction uses the aux Ttheta Tilde Fourier deriv zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5225-L5244
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5225-L5244

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_TthetaTildeFourier_deriv_zero_outside
    (b : windowBasedBumpFunctions) (m : ℕ) (xi : ℝ)
    (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_TthetaTildeFourier b) xi = 0 := by sorry
