-- Prove2me | Theorems.hex_6d.hex_19.Thm_Auto_tThetaTildeFourier_support
-- name    : Auto.tThetaTildeFourier_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:23.159138+00:00
-- url     : https://prove2.me/theorems/6d19873e-abd5-5fec-acaf-f5f5df75ed07
-- title:
--   Auto: t Theta Tilde Fourier support
-- statement:
--   Fourier support of the logarithmic derivative of thetaTilde.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4849-L4853
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4849-L4853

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

theorem Auto.tThetaTildeFourier_support (b : windowBasedBumpFunctions) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) ⊆
      aux_frequencyAnnulus := by sorry
