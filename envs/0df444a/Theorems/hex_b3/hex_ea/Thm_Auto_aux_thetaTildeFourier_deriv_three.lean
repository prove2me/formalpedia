-- Prove2me | Theorems.hex_b3.hex_ea.Thm_Auto_aux_thetaTildeFourier_deriv_three
-- name    : Auto.aux_thetaTildeFourier_deriv_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:28.908369+00:00
-- url     : https://prove2.me/theorems/b3ea0fb8-c912-4843-9706-cbf24f96f325
-- title:
--   Auto: aux theta Tilde Fourier deriv three
-- statement:
--   The Auto construction uses the aux theta Tilde Fourier deriv three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4986-L5017
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4986-L5017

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

theorem Auto.aux_thetaTildeFourier_deriv_three
    (b : windowBasedBumpFunctions) (xi : ℝ) :
    iteratedDeriv 3 (aux_phiThreeBC.C b) xi =
      3 * (2 * Real.pi * Complex.I) *
        iteratedDeriv 2 (aux_thetaTildeFourier b) xi +
      (2 * Real.pi * Complex.I * (xi : ℂ)) *
        iteratedDeriv 3 (aux_thetaTildeFourier b) xi := by sorry
