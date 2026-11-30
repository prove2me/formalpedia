-- Prove2me | Theorems.hex_6a.hex_4b.Thm_Auto_phiFour_fourier_pair_eq
-- name    : Auto.phiFour_fourier_pair_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:35:08.772254+00:00
-- url     : https://prove2.me/theorems/6a4bdfb1-9494-58b5-aefa-bb6b73af3af7
-- title:
--   Auto: phi Four fourier pair eq
-- statement:
--   The translation phases cancel in the paired Fourier product of `phiFour`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4534-L4583
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4534-L4583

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

theorem Auto.phiFour_fourier_pair_eq (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) xi *
      FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) (-xi) =
      (((2 : ℝ) ^ (2 * k) : ℝ) : ℂ) *
        FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi) := by sorry
