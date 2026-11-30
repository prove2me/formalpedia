-- Prove2me | Theorems.hex_cc.hex_b5.Thm_Auto_phiFour_T_fourier_pair_eq
-- name    : Auto.phiFour_T_fourier_pair_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:04:26.809802+00:00
-- url     : https://prove2.me/theorems/ccb57000-a288-5f94-9e6f-6e4e5aaeeadd
-- title:
--   Auto: phi Four T fourier pair eq
-- statement:
--   The translation phases cancel in the paired Fourier product of `T phiFour`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5461-L5511
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5461-L5511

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

theorem Auto.phiFour_T_fourier_pair_eq (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ =>
        ((Auto.aux_T
          (fun y : ℝ => windowBasedBumpFunctions.phiFour b k y) x : ℝ) : ℂ)) xi *
      FourierTransform.fourier
        (fun x : ℝ =>
          ((Auto.aux_T
            (fun y : ℝ => windowBasedBumpFunctions.phiFour b k y) x : ℝ) : ℂ)) (-xi) =
      (2 * Real.pi * Complex.I * (xi : ℂ) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi -
        ((2 : ℝ) ^ k : ℂ) * (xi : ℂ) *
          iteratedDeriv 1 (FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi) *
      (2 * Real.pi * Complex.I * ((-xi) : ℂ) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi) -
        ((2 : ℝ) ^ k : ℂ) * ((-xi) : ℂ) *
          iteratedDeriv 1 (FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) (-xi)) := by sorry
