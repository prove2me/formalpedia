-- Prove2me | Theorems.hex_79.hex_75.Thm_Auto_aux_thetaTildeFourier_deriv_zero
-- name    : Auto.aux_thetaTildeFourier_deriv_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:08.048195+00:00
-- url     : https://prove2.me/theorems/7975614a-fc6b-4178-b030-ebd178479380
-- title:
--   Auto: aux theta Tilde Fourier deriv zero
-- statement:
--   The Auto construction uses the aux theta Tilde Fourier deriv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4930-L4935
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4930-L4935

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

theorem Auto.aux_thetaTildeFourier_deriv_zero
    (b : windowBasedBumpFunctions) (xi : ℝ) :
    iteratedDeriv 0 (aux_phiThreeBC.C b) xi =
      (2 * Real.pi * Complex.I * (xi : ℂ)) * aux_thetaTildeFourier b xi := by sorry
