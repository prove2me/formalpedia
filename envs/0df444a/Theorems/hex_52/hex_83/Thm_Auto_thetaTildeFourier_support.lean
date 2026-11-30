-- Prove2me | Theorems.hex_52.hex_83.Thm_Auto_thetaTildeFourier_support
-- name    : Auto.thetaTildeFourier_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:02:32.603501+00:00
-- url     : https://prove2.me/theorems/52835d44-22ac-5b17-b092-a97b37b09397
-- title:
--   Auto: theta Tilde Fourier support
-- statement:
--   Fourier support of the primitive thetaTilde.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4842-L4846
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4842-L4846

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

theorem Auto.thetaTildeFourier_support (b : windowBasedBumpFunctions) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) ⊆
      aux_frequencyAnnulus := by sorry
