-- Prove2me | Theorems.hex_d1.hex_2b.Thm_Auto_aux_thetaTildeFourier_formula
-- name    : Auto.aux_thetaTildeFourier_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:12:33.062698+00:00
-- url     : https://prove2.me/theorems/d12bfb73-dea0-585f-9350-297ba1b17aa8
-- title:
--   Auto: aux theta Tilde Fourier formula
-- statement:
--   The Auto construction uses the aux theta Tilde Fourier formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4874-L4879
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4874-L4879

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

theorem Auto.aux_thetaTildeFourier_formula (b : windowBasedBumpFunctions) :
    aux_phiThreeBC.C b = fun xi : ℝ =>
      (2 * Real.pi * Complex.I * (xi : ℂ)) * aux_thetaTildeFourier b xi := by sorry
